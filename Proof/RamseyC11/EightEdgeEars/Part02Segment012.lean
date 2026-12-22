module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment011


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group23_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w10431, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w377, some w15, none, some w254, some w10229, some w3067, none,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w5495, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2309448481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785357335, group23_pathWords0, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords0.checked 22316785357335 = true from checked_of_cells (cells := group23_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w12851, some w820, some w837,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, none, some w4147, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, some w588, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9135, none, some w7818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181808177, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306486564, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322224151, group23_pathWords1, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords1.checked 22317322224151 = true from checked_of_cells (cells := group23_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4331, some w26739, some w320, some w837,
  some w4171, some w41, none, none, some w17, some w377, some w4566, some w26738, some w328, some w10226, some w4363, none,
  none, none, none, none, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, some w1168, none, none, none, none, none, none,
  some w693, some w471, some w4364, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, some w1917, none, some w1089, none, none, none, none, none, none, none, some w3376,
  none, some w17591, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group23_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708462369, 27189027617, 31764095777, 36951184417,
  39819125537, 45507564577, 0, 0, 15729124674, 18630681362, 22708462354, 27189027602, 31764095762,
  36848433714, 39819125522, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 43793352549, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 1699324705, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2309449026, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group23_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22318932836887, group23_pathWords2, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords2.checked 22318932836887 = true from checked_of_cells (cells := group23_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w488, some w4138, some w14, some w4149, none, some w4596,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, none, some w4793, none, none,
  none, none, none, none, none, some w368, none, some w362, some w16, some w381, none, none,
  none, none, some w5528, some w18300, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w9135, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group23_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15728006177, 18681930529, 23211909921, 27271865121, 0, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24032981284,
  27270983972, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2306486564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group23_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22321080320535, group23_pathWords3, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords3.checked 22321080320535 = true from checked_of_cells (cells := group23_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, none, some w76, some w110, some w13, none, none,
  some w26, some w2, some w824, none, none, some w75, some w228, some w12, none, none, none, some w25,
  some w3557, none, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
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
  none, none, none, none, none, none, none, none, none, some w4530, some w17217, none,
  none, none, none, none, some w2163, some w2663, none, none, some w5763, none, none, none,
  none, none, some w24738, some w6876, none, none, none, none, none, none, none, none,
  some w611, some w12690, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group23_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 591218950930,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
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
  0, 0, 0, 712397873, 878082593, 0, 0, 0, 0,
  0, 2557891633, 2808431393, 0, 0, 980833298, 0, 0, 0,
  0, 0, 2558145554, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603, 2808430883, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group23_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437551, group23_pathWords4, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords4.checked 22437044437551 = true from checked_of_cells (cells := group23_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, none, none, some w1135, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w51, some w15, none, none, some w1903, some w124, some w88,
  none, none, none, some w158, some w111, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, none, some w28615, none, none, none, none, none,
  none, some w400, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w479, some w1551, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  none, some w17589, some w398, none, none, none, none, none, none, none, none, some w24500,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11160
]
private def group23_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 0, 40930320724, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36409840726, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  0, 2309448978, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 2309448979, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585876088
]⟩

private def group23_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437583, group23_pathWords5, 3, [1, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords5.checked 22437044437583 = true from checked_of_cells (cells := group23_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w2906, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w1491, none, some w75, none, some w12, none, none, none, some w25,
  none, some w2005, none, none, none, none, none, none, none, none, some w77, some w344,
  none, some w15657, some w2917, some w1781, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w6459, some w6126, some w526,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w4351, some w7932, some w85, some w1132,
  none, none, none, some w158, some w111, none, some w5820, some w9330, some w18905, some w1251, none, none,
  none, none, some w264, some w168, some w895, some w18772, some w3545, some w3550, none, none, none, none,
  none, some w400, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w479, some w1674, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w167, none, none, none, none, none, none, none, none, none, some w711, some w161,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17855
]
private def group23_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690740305, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 444690732355, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690800980,
  0, 591218938420, 654820059700, 728121020980, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27793175633, 32373879889, 36344969761,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36951183666, 40926266130, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871939, 36951183651, 40930252099, 45507563811, 0, 0, 0, 0, 23211909684,
  27793170740, 32373940564, 36951183668, 40926253620, 45507563828, 0, 0, 0, 0,
  0, 27793175061, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36408734806, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808418868
]⟩

private def group23_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437607, group23_pathWords6, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords6.checked 22437044437607 = true from checked_of_cells (cells := group23_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w490,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, none, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w51, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, some w158, some w111, some w2597, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1322, some w3847, some w162, some w365, none, none, none, none,
  none, some w752, some w21, none, some w583, none, none, none, none, none, none, none,
  some w862, some w471, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w35, none, none, none, none, none, none, none, none, none, some w1129, some w37,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w12574, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group23_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 0, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373871444, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36409779286, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2275628065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group23_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437783, group23_pathWords7, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords7.checked 22437044437783 = true from checked_of_cells (cells := group23_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, some w31960, none, none, none,
  some w26, some w2, some w4016, none, some w422, some w1028, some w9478, some w50, none, none, none, some w25,
  some w3077, none, some w2614, some w1135, some w31958, some w56, none, none, none, none, some w27, none,
  some w265, none, some w1658, none, none, none, none, none, none, some w31, none, some w8055,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w1503, some w27850,
  some w18911, none, none, none, none, some w51, some w15, none, none, some w11427, some w124, some w88,
  none, none, none, some w158, some w111, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1374, some w11458, some w4369, some w546, none, none, none, none,
  none, some w675, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14699, some w14795, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group23_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 654884169025,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 591218950450,
  654885409810, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  591218950435, 654884029795, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591218811205, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373957953, 36408878401,
  40930338113, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36410119186, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373880404, 36951175700, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558140741, 2808291653, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group23_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044441615, group23_pathWords8, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords8.checked 22437044441615 = true from checked_of_cells (cells := group23_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, none, some w1028, some w228, some w50, none, none, none, some w25,
  some w744, none, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w13411, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, none, none, none, none, none,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w563, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14443, some w23398, some w996,
  some w5767, none, none, none, none, none, none, none, some w5763, some w3129, some w9101, none,
  none, none, none, none, none, none, none, some w7249, some w14513, none, none, none,
  none, none, none, none, none, none, some w9106
]
private def group23_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654885131365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909652,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598172993, 849831233, 1164419873, 1416078113, 0, 0,
  0, 0, 0, 0, 0, 980833298, 1164419858, 1416078098, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 1416077843,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848788
]⟩

private def group23_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044445711, group23_pathWords9, 2, [0, 1, 2, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords9.checked 22437044445711 = true from checked_of_cells (cells := group23_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w3182, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31737, some w525, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w7320, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, none, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w2296, some w928, none, none, none, none, none,
  none, some w308, some w169, some w28191, some w1767, some w3691, none, none, none, none, none, none,
  some w336, some w1674, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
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
private def group23_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434918561905, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591213507670, 654884025430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 0, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36950844229, 40930251589, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40920822870, 45507228758, 0, 0,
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

private def group23_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044470311, group23_pathWords10, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords10.checked 22437044470311 = true from checked_of_cells (cells := group23_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, none, none, some w1135, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, none, some w1903, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, none, some w1744, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  none, some w24494, some w398, none, none, none, none, none, none, none, none, some w24495,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12625
]
private def group23_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  0, 2309444626, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 2309444627, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585871736
]⟩

private def group23_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044961807, group23_pathWords11, 3, [1, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords11.checked 22437044961807 = true from checked_of_cells (cells := group23_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w1111, some w1028, some w31832, some w50, none, none, none, some w25,
  none, none, some w1556, some w1135, some w31831, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w18096, some w15, some w26685, some w9252, some w1903, some w124, some w88,
  none, none, none, some w14913, some w111, some w26684, some w4781, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w27514, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w8434
]
private def group23_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508217039410, 591218950450,
  653176240690, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508217039395,
  591218950435, 653176240675, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630744082, 23211909906, 27180694066, 31763564962,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630744083, 23211909651, 27180694051,
  31763564963, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 34681288276, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558145044
]⟩

private def group23_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437046534671, group23_pathWords12, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords12.checked 22437046534671 = true from checked_of_cells (cells := group23_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, some w4034, none, none, none,
  some w26, some w2, some w19424, none, some w131, some w1028, some w4033, some w50, none, none, none, some w25,
  some w30439, none, some w921, some w1135, some w15665, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w5251, some w3061, some w5551,
  some w18862, none, none, none, none, some w51, some w15, some w5805, some w708, some w5550, some w124, some w88,
  none, none, none, some w158, some w111, some w18279, some w2020, some w15154, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w27563, some w1726, some w1542, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23680, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14699
]
private def group23_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 653999448865,
  0, 0, 0, 251665994770, 298089816850, 371423985970, 0, 508224447250, 591218950450,
  653999448850, 728121033010, 0, 0, 0, 298089816595, 371423985955, 0, 508224446995,
  591218950435, 653999448595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27187979041, 31764027937, 35524158241,
  40874965537, 0, 0, 0, 0, 18630613554, 23211909906, 27187979026, 31764027954,
  35524158226, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27187978771,
  31764027939, 35524157971, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 35453577061, 40930320709, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418174995,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558140741
]⟩

private def group23_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437061214735, group23_pathWords13, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords13.checked 22437061214735 = true from checked_of_cells (cells := group23_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w19426, none, some w132, some w76, some w4034, some w13, none, none,
  none, some w2, some w19425, none, some w131, some w75, some w4033, some w12, none, none, none, some w25,
  none, none, some w921, none, some w15665, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w18368, some w3061, some w5551,
  some w80, some w449, none, none, some w183, some w51, some w15, some w18367, some w708, some w5550, some w85, some w204,
  none, none, none, some w158, some w111, some w18279, some w2020, some w15154, some w28498, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w27569, some w1767, some w2451, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4307, none,
  none, none, some w17726, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12621
]
private def group23_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371423986465, 0, 508224447265, 591218950945, 653999448865,
  728121033505, 0, 0, 0, 298089816850, 371423986450, 0, 508224447250, 591218950930,
  653999448850, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 653999448595, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27826602785, 31764027937, 35524158241,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27826602770, 31764027954,
  35524158226, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27187978771,
  31764027939, 35524157971, 40874965539, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 35485034341, 40930251589, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 0, 2591572754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558141253
]⟩

private def group23_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437061214759, group23_pathWords14, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords14.checked 22437061214759 = true from checked_of_cells (cells := group23_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w11681, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, some w15566, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w11734, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  some w4001, none, none, none, none, some w51, some w15, some w11340, some w289, some w1903, some w4174, some w88,
  none, none, none, some w158, some w111, some w15052, some w1158, some w1744, some w10266, some w93, none, none,
  none, none, some w563, some w11327, some w3662, some w11399, some w28519, none, none, none, none, none,
  none, some w675, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23844, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group23_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 445225713970, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 445225713955, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654285877780, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  40892867361, 0, 0, 0, 0, 18630613554, 23211909906, 27826607122, 31768290066,
  36951184402, 40892867346, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27826607123,
  31768289811, 36951184403, 40892867091, 45507564563, 0, 0, 0, 0, 23211909652,
  27254206996, 31768289812, 35810587156, 40892867092, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1703387667, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group23_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437077991951, group23_pathWords15, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group23_pathWords15.checked 22437077991951 = true from checked_of_cells (cells := group23_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w31220, some w76, some w32298, some w13, none, none,
  none, none, none, none, some w31219, some w75, some w32297, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w31880, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25896, none, none, none, none, some w27504, some w9331,
  some w80, none, none, none, none, none, none, none, some w27505, some w3283, some w85, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w1904, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, some w1499, some w250, some w2430, none, none, none, none, none, none, none,
  some w6054, some w1021, some w6860, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24241, some w2434, none, none, none, none, none, none, none,
  none, none, some w10049
]
private def group23_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 526542783265, 591218950945, 663444865825,
  728121033505, 0, 0, 0, 0, 0, 0, 526542783250, 591218950930,
  663444865810, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654573704005, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11400533041, 0, 0, 0, 0, 32908923953, 36951184433,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 32908923954,
  36951184434, 40926266130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 2019902241,
  2271560481, 2556773153, 0, 0, 0, 0, 0, 0, 0,
  2019902226, 2271560466, 2556773138, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253664935, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002792
]⟩

private def group23_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162233639463, group23_pathWords16, 2, [0, 1, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords16.checked 22162233639463 = true from checked_of_cells (cells := group23_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w19461, none, some w76, none, some w13, none, none,
  none, none, none, some w19460, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, some w19663, none, some w1495, none, none, none, none, some w77, none,
  none, some w8700, none, some w5367, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19659, some w525, some w19909,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1406, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w209, some w1282, none, some w3980, some w9331,
  some w80, some w449, none, none, some w1898, some w683, some w18172, none, some w5539, some w3283, some w85, some w204,
  none, none, none, some w678, some w111, none, none, none, some w18789, none, none, none,
  none, none, some w2593, some w168, none, some w11429, some w11460, some w1588, none, none, none, none,
  none, some w3393, some w169, some w18647, some w1767, some w19182, none, none, none, none, none, none,
  some w3400, some w1674, some w2505, some w19183, none, none, none, none, none, none, none, some w2811,
  some w167, some w2349, none, none, none, none, none, none, none, none, some w2761, some w161,
  none, none, none, none, none, none, none, none, none, some w19178, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17535, none, some w9172, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group23_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434918553745, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 434917443490, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  588723479875, 0, 696213005635, 0, 0, 0, 0, 371390554420, 0,
  0, 588732069460, 0, 696616777300, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582657127510, 654884025430, 719559210070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 726154892920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613537, 23211909681, 0, 31763671697, 36951184433,
  40926266145, 45507564593, 0, 0, 14049315090, 18630611250, 22600583074, 0, 31763667362,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211909651, 0,
  0, 0, 38967665987, 0, 0, 0, 0, 0, 23211872820,
  27793170740, 0, 36795217492, 38976255572, 43513312852, 0, 0, 0, 0,
  0, 27792581445, 32373871429, 36416070469, 40930251589, 44972450629, 0, 0, 0,
  0, 0, 0, 32364442710, 36408734806, 40930260054, 44972454998, 0, 0,
  0, 0, 0, 0, 0, 36794746215, 41373877607, 45384680807, 0,
  0, 0, 0, 0, 0, 0, 0, 38960125560, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934902297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2299671638, 0, 2836542550, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group23_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162434966055, group23_pathWords17, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group23_pathWords17.checked 22162434966055 = true from checked_of_cells (cells := group23_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w976, none, some w1134, none, none, none, none,
  some w26, some w2, some w3702, some w975, none, some w1133, some w228, some w50, none, none, none, some w25,
  some w3864, some w1289, none, some w1879, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w31523,
  none, some w825, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w4331, some w11320, some w320, some w18678,
  some w4171, none, none, none, none, some w51, some w4566, some w7864, some w328, some w1903, some w4363, some w88,
  none, none, none, some w158, some w10129, some w18283, some w1432, some w1744, some w10260, some w93, none, none,
  none, none, some w563, some w82, none, none, none, none, none, none, none, none,
  none, some w675, some w86, some w27942, some w1726, some w5855, none, none, none, none, none, none,
  some w725, some w1551, some w4370, some w1770, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24574
]
private def group23_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  0, 0, 0, 251665994770, 298089816850, 371390157730, 435025322770, 0, 589574939410,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 371390157475, 435025322515, 0,
  589574939155, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 589504358245, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22708462369, 27189082657, 31764095777, 36848433697,
  39819125537, 0, 0, 0, 0, 18630613554, 22708462354, 27189082674, 31764095762,
  36951184402, 39819125522, 45507564562, 0, 0, 0, 18630613539, 22708462099, 27189082659,
  31764095507, 36951184403, 39819125267, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36843988837, 40930320709, 43508139877, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2484284024
]⟩

private def group23_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22439191921167, group23_pathWords18, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords18.checked 22439191921167 = true from checked_of_cells (cells := group23_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w3868, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, some w4022, none, some w1135, some w227, some w56, none, none, none, none, some w27, some w11669,
  none, some w11711, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31537, some w978, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12773, none, none, some w4571, none, some w4793, some w124, none,
  none, none, none, none, none, some w15019, none, some w15212, some w123, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1551, some w4370, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w768, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, some w312,
  none, some w24337, some w24599, none, none, none, none, none, none, some w1385, none, some w24338,
  some w24598, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17530, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24587
]
private def group23_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444685620130, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444685619875, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 436349841940,
  0, 589861368340, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589821061750, 654885131350, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15695696914, 0, 0, 27271865106, 0,
  36866335506, 40926265650, 0, 0, 0, 0, 0, 0, 27271864851,
  0, 36866335251, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 1737073426,
  0, 2276021266, 2506597138, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2276021267, 2506596883, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275546198, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504075896
]⟩

private def group23_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22441339404815, group23_pathWords19, 2, [1, 2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords19.checked 22441339404815 = true from checked_of_cells (cells := group23_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1631, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w19478,
  none, some w19670, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w19668, some w525, some w1304,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18017, some w18035, some w4138, some w14, some w1025, some w4789, some w13006,
  some w80, some w13211, none, none, some w183, some w4328, some w15, some w1043, none, some w13005, some w85, some w13210,
  none, none, none, some w14930, some w111, some w15019, none, some w15212, none, none, none, none,
  none, none, some w18236, some w168, some w1791, some w18690, some w18831, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w3169, none, none, none, none, none, none, none, some w385,
  some w167, some w2450, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group23_pathWords20 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444685629985, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 436349837620,
  0, 589861364020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 589823027830, 654884025430, 696108030070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11400729649, 14052522529, 18681930529, 23211909921, 27792851745, 32368769569, 36416340769,
  40926266145, 44972720929, 0, 0, 14049315234, 18681930514, 23211909906, 27792851730, 0,
  36416340754, 40926266130, 44972720914, 0, 0, 0, 18681930259, 23211909651, 27271864851,
  0, 36866335251, 0, 0, 0, 0, 0, 0, 24032977204,
  27793170740, 31769370932, 36866335284, 40105550132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43541436534, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751879, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group23_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22441339404839, group23_pathWords20, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords20.checked 22441339404839 = true from checked_of_cells (cells := group23_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w4842, none, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w3301,
  some w195, some w3560, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w3881, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w213, some w5239, some w14, some w6115, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5240, some w1024, some w554, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w146, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, some w996,
  some w17322, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23601, some w17321, some w23915, none, none,
  none, none, none, none, none, none, some w3258, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group23_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690879025, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 320385470995, 371390562835, 444690878995, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820119460, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124641, 20024091937, 23211909921, 27793179937, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 20024091939, 23211910179, 27793179155,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 1164419873, 1450852913, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1249268243, 1450852883,
  1738822163, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group23_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361298071, group23_pathWords21, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords21.checked 22849361298071 = true from checked_of_cells (cells := group23_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w147, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1764, some w1976, some w1707,
  some w10280, some w141, none, none, some w17, some w2249, some w15, some w4998, some w1975, some w1706, some w10279, some w142,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w10278, none, none, none, none, none, none, none,
  some w3533, some w9297, some w11494, none, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12531,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group23_pathWords22 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793179185, 32374018849, 36951184161,
  40930399009, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179954, 32374018834,
  36951184146, 40930398994, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 40930386229, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36410889046, 40930386774, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1738822418,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group23_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361298199, group23_pathWords22, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords22.checked 22849361298199 = true from checked_of_cells (cells := group23_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w4027, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w3082, some w28, some w31970, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6445, some w14, some w1764, some w5262, some w290,
  some w28625, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, some w4139, some w1024, some w554, some w6473, some w27858, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w5846, none, none, none, none, none,
  none, some w87, some w21, some w5552, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w17678, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group23_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517984313905, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517984313875,
  591218950675, 654886396435, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091185, 23211909921, 27793179185, 32374019617, 36344996641,
  40930399777, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 20024091155, 23211910179, 27793179155,
  32374019619, 36411105811, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40930322004, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2558149139, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group23_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361299991, group23_pathWords23, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group23_pathWords23.checked 22849361299991 = true from checked_of_cells (cells := group23_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w636, none, some w1028, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3974, none, some w290,
  some w9362, none, none, none, none, some w51, some w15, some w2076, none, some w292, some w124, some w88,
  none, none, none, none, some w3145, some w2288, none, some w1744, some w6159, some w93, none, none,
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
  none, none, some w11169
]
private def group23_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 0, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27190200097, 0, 36344996641,
  41411834417, 0, 0, 0, 0, 18630613554, 23211909906, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36951184403, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2587964024
]⟩

private def group23_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361363471, group23_pathWords24, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group23_pathWords24.checked 22849361363471 = true from checked_of_cells (cells := group23_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w2250, some w1764, none, some w290,
  some w3167, some w41, none, none, some w17, some w51, some w2331, some w7323, none, some w292, some w3290, none,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group23_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22726341409, 27793179185, 0, 36344996641,
  41411834657, 45507564577, 0, 0, 15729124674, 18630613554, 22726341394, 27190200114, 0,
  36344996626, 41411834642, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group23_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361429015, group23_pathWords25, 3, [4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords25.checked 22849361429015 = true from checked_of_cells (cells := group23_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w7447, none, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w2552, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w290,
  some w4602, some w41, none, none, some w17, some w273, some w15, some w303, none, some w292, some w5030, none,
  none, none, none, none, some w5526, some w554, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4312, none, some w12565, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group23_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435815072305, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435815072275, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36344996641,
  40925176609, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36344996626, 40925176594, 0, 0, 0, 0, 0, 23498211859, 27793179155,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733600033, 0,
  2270470945, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group23_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361822231, group23_pathWords26, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords26.checked 22849361822231 = true from checked_of_cells (cells := group23_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1453, some w3870, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w218, some w2511, some w28, some w19752, some w0, none, none, none, none, some w7, none,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w3059, some w275, some w290,
  some w4001, some w41, none, none, some w17, some w51, some w15, some w3151, some w289, some w292, some w4174, none,
  none, none, none, none, some w1024, some w18296, some w3281, some w18564, some w16, some w92, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w17678, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group23_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 445225714225, 508292645425, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 445225714195, 508292645395,
  591218950675, 654285881875, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788616481, 31768290081, 36344996641,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788616466, 31768290066,
  36344996626, 40892867346, 0, 0, 0, 0, 0, 23211910179, 27254211091,
  32908853779, 35810591251, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2558149139, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group23_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849394852375, group23_pathWords27, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords27.checked 22849394852375 = true from checked_of_cells (cells := group23_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1713, some w976, none, some w1134, some w152, some w11, none, none,
  none, some w2, some w1712, some w975, none, some w1133, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w4331, some w3396, some w320, some w290,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w3395, some w328, some w292, some w4363, none,
  none, none, none, none, some w280, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w13015, some w583, some w1168, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23691, none,
  none, some w7793, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group23_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390194465, 435025322785, 0, 589574939425, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 371390194450, 435025322770, 0, 589574939410,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708462369, 27792810785, 31764095777, 36344996641,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27792810770, 31764095762,
  36344996626, 39819125522, 0, 0, 0, 0, 0, 23211885075, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36845102949, 40930316869, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419278898, 0,
  0, 2271562290, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group23_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22851508781591, group23_pathWords28, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords28.checked 22851508781591 = true from checked_of_cells (cells := group23_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w2004, none, some w147, some w152, some w11, none, none,
  none, some w2, none, some w2003, none, none, some w151, none, none, none, none, none,
  some w195, some w30628, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w4349, some w290,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, some w4348, some w292, some w1201, none,
  none, none, none, none, some w26571, some w368, some w4784, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12597
]
private def group23_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444685656865, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 444685656850, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 436349846035, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 32368796449, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 32368796434,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 24032985619, 27792851475,
  31769379347, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2504145528
]⟩

private def group23_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22853656265239, group23_pathWords29, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords29.checked 22853656265239 = true from checked_of_cells (cells := group23_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w147, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w1028, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, some w1343, some w1920, some w1903, some w363, some w88,
  none, none, none, none, none, some w1354, some w424, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group23_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 591218950705, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 591218950450,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183762, 32374079794,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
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

private def group23_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117111839, group23_pathWords30, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords30.checked 23399117111839 = true from checked_of_cells (cells := group23_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1028, none, some w50, none, none, none, some w476,
  none, some w731, none, some w1135, none, some w56, none, none, none, none, some w27, some w5064,
  none, some w6567, some w550, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w11337, some w1572, some w7933,
  some w353, some w1037, none, none, none, some w51, some w15, some w1343, some w1920, some w1903, some w363, some w88,
  none, none, none, none, none, some w2749, some w2169, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w82, some w12948, some w997, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w14443, none, some w996,
  none, some w149, none, none, none, none, none, none, none, some w3129, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23917
]
private def group23_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690932500,
  0, 591218942740, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183281, 32373941569, 36951183921,
  40926290721, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374079794,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183251,
  32374079779, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374072084, 36345360916, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598172993, 0, 1164419873, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738875668
]⟩

private def group23_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117111951, group23_pathWords31, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group23_pathWords31.checked 23399117111951 = true from checked_of_cells (cells := group23_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1028, none, some w50, none, none, none, none,
  none, some w731, none, some w1135, none, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6443, some w14, some w11328, none, some w8558,
  some w353, none, none, none, some w11248, some w51, some w15, some w1343, some w1920, some w1903, some w363, some w88,
  none, none, none, some w2286, some w767, some w2886, some w2169, some w2760, some w123, some w93, none, none,
  none, none, some w12843, some w82, none, some w997, some w13151, none, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w10246,
  some w113, none, none, none, none, none, none, none, none, none, some w9363, some w114,
  none, none, none, none, none, none, none, none, none, some w10337, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14720
]
private def group23_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18699809329, 23211909921, 27289743921, 0, 36949094961,
  40926290721, 0, 0, 0, 13226383474, 18630613554, 23211909906, 27793183762, 32374079794,
  36951184402, 40926290706, 45507564562, 0, 0, 0, 18699809299, 22567946659, 27289743891,
  32374079779, 36949094931, 40926265635, 45507564563, 0, 0, 0, 0, 24319042324,
  27793175060, 0, 36345360916, 41429705492, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36948939559, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360214409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589201016
]⟩

private def group23_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117177359, group23_pathWords32, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords32.checked 23399117177359 = true from checked_of_cells (cells := group23_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, none, none, some w1321, some w424, some w1159, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group23_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group23_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117242903, group23_pathWords33, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords33.checked 23399117242903 = true from checked_of_cells (cells := group23_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w363, none,
  none, none, none, none, none, some w1321, some w424, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w502, some w4367, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23919, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group23_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36345360676, 40925540644, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1738883603, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group23_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117636119, group23_pathWords34, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords34.checked 23399117636119 = true from checked_of_cells (cells := group23_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, some w231, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, some w63, some w4025, some w28, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, none, some w7347, none,
  some w353, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w424, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17486, none,
  some w11171, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group23_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 444690940465, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 444690940435, 508326068755,
  591218950675, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 0, 31770379297, 0,
  40926290721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374080019, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2056798739, 0, 2591572499, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group23_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399133889047, group23_pathWords35, 2, [0, 2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords35.checked 23399133889047 = true from checked_of_cells (cells := group23_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w3084, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w2748, some w1466, some w4596,
  some w353, some w41, none, none, some w17, some w4328, some w15, some w2807, none, some w4793, some w363, none,
  none, none, none, none, none, some w368, some w424, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w4350, some w502, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w17558, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12597
]
private def group23_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 589861368100, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27792876321, 32374080049, 36866335521,
  40926290721, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27792876306, 0,
  36866335506, 40926290706, 0, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 32369160484, 36345360676, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304389412, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504145528
]⟩

private def group23_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23403412079127, group23_pathWords36, 3, [3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group23_pathWords36.checked 23403412079127 = true from checked_of_cells (cells := group23_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, none, none, some w3992, some w363, none,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w2659, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group23_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2271585057, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group23_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23416296981015, group23_pathWords37, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords37.checked 23416296981015 = true from checked_of_cells (cells := group23_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w390, some w147, some w3882, some w11, none, none,
  some w26, some w2, some w285, none, some w977, some w1028, some w6572, some w50, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, some w1035, some w1445, some w1903, some w7947, some w88,
  none, none, none, none, none, none, some w1446, some w2979, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11095, none, none, some w12623, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group23_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36413194771, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40930320709, 0, 0, 0, 0,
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
  0, 0, 1738744133, 0, 0, 2558144837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group23_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739615, group23_pathWords38, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords38.checked 24498628739615 = true from checked_of_cells (cells := group23_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, none, some w712, some w75, some w4428, some w12, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w749, some w5830,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w2335, some w5829, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group23_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32374150177, 36413195041,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group23_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739639, group23_pathWords39, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords39.checked 24498628739639 = true from checked_of_cells (cells := group23_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w6571, none, none, none,
  some w26, some w2, none, some w600, some w977, some w1028, some w6572, some w50, none, none, none, some w476,
  none, none, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, some w109,
  some w7464, some w6567, some w31973, some w580, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w15129, some w7933,
  some w28631, some w1037, none, none, none, some w51, some w15, none, some w1445, some w1903, some w7947, some w88,
  none, none, none, none, none, none, some w3280, some w2297, some w28630, some w176, none, none,
  none, none, some w201, some w82, some w10195, some w13059, some w1315, some w920, none, none, none, none,
  none, some w146, some w86, some w1422, some w2215, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8434, some w10077,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group23_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 654825432385,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 591218942740, 654888477460, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32374149681, 36951183921,
  40930529841, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 0, 0, 0,
  32374149651, 36951183891, 40930529811, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374149652, 36951183892, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36350140741, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558145044, 2808423188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group23_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739727, group23_pathWords40, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group23_pathWords40.checked 24498628739727 = true from checked_of_cells (cells := group23_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, some w109,
  none, none, some w1801, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w522, none, none, some w3280, some w2979, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w14643, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group23_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36413194771, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2275824673, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group23_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739735, group23_pathWords41, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group23_pathWords41.checked 24498628739735 = true from checked_of_cells (cells := group23_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, some w147, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w1985, some w630, some w13413, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, some w2293, some w1707,
  some w15309, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w1706, some w15308, some w142,
  none, none, none, none, none, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w13004, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w4547, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group23_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 591218950705, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 591218946340, 654888481060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 32374149921, 36951184161,
  40930530081, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36951184146, 40930530066, 45507564306, 0, 0, 0, 0, 0, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36413190436, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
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
  0, 0, 1738740293, 0, 0, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group23_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739863, group23_pathWords42, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords42.checked 24498628739863 = true from checked_of_cells (cells := group23_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w8067, none, none, none,
  some w26, some w2, some w698, none, some w977, some w1028, some w6572, some w50, none, none, none, none,
  some w609, none, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  some w72, none, some w746, none, none, none, none, none, none, some w31, some w10419, some w10439,
  some w834, some w800, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w11426,
  none, none, none, none, none, some w51, some w15, none, some w1445, some w1903, some w7947, some w88,
  none, none, none, some w1173, none, none, some w1446, some w1744, some w10282, some w93, none, none,
  none, none, some w201, some w82, some w11390, some w18770, some w1315, some w1451, none, none, none, none,
  none, some w239, some w86, some w1422, some w1726, some w1359, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w25384, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group23_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 654885152065,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690800965, 517986201925, 591218749765, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36409861441,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  32374150163, 36951184403, 40930530323, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374137620, 36951171860, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40930320709, 45507551557, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2557878597, 2808230213, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group23_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628741647, group23_pathWords43, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords43.checked 24498628741647 = true from checked_of_cells (cells := group23_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12480, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group23_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1411807793, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group23_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628741655, group23_pathWords44, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords44.checked 24498628741655 = true from checked_of_cells (cells := group23_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, none, none, none, some w4155, some w2979, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w14643, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group23_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374145555, 36413194771, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2275824673, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group23_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628747799, group23_pathWords45, 3, [0, 2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group23_pathWords45.checked 24498628747799 = true from checked_of_cells (cells := group23_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w6890, some w3653, some w277, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14487, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, some w3809, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group23_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633819939, 23263212051, 27181681059,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164603923, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group23_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628805143, group23_pathWords46, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords46.checked 24498628805143 = true from checked_of_cells (cells := group23_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, some w147, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w9244, some w749, some w4353,
  some w4607, some w41, none, none, some w17, some w51, some w203, some w692, none, some w5012, some w7941, none,
  none, none, none, none, some w9223, some w5814, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group23_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 591218950705, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 28614017585, 32374150177, 36311573281,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36311573266, 40924178994, 0, 0, 0, 0, 0, 23263212579, 28614017555,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group23_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498629001751, group23_pathWords47, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords47.checked 24498629001751 = true from checked_of_cells (cells := group23_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w753, some w10373, some w314, none, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w276, none,
  none, none, none, none, none, none, none, none, none, some w175, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, none, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26016, none, none, none, some w749, none,
  some w4607, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1271, none, some w16, some w92, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w619, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8378, none,
  none, none, some w5213, none, some w6418, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14613, none,
  some w2872, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w25343, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6874
]
private def group23_pathWords48 : PathTable 10 := ⟨#[
  0, 156069697585, 243109614625, 298091905825, 0, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15160726561, 0, 0, 0, 32374150177, 0,
  40930530337, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32374150179, 0, 40926265875, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 947278881, 0, 0, 0, 1990820641,
  0, 2590475041, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2053456403, 0, 2590327315, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2790531975,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531977
]⟩

private def group23_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24223759221271, group23_pathWords48, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords48.checked 24223759221271 = true from checked_of_cells (cells := group23_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, none,
  some w3703, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w4330, some w5251, some w3982, some w5551,
  some w4000, some w41, none, none, some w17, some w51, some w4565, some w5805, some w3981, some w5550, some w4173, none,
  none, none, none, none, some w26514, some w6116, some w5005, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w4547, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group23_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 0, 371423986195, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22690571041, 27187979041, 32285041441, 35524158241,
  40874976033, 45507564577, 0, 0, 15729124674, 18630613554, 22690571026, 27187979026, 32285041426,
  35524158226, 40874976018, 0, 0, 0, 0, 0, 23261102611, 27826602515,
  31853134355, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 43774150501, 0, 0, 0,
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
  0, 0, 1738740293, 0, 0, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group23_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498645516823, group23_pathWords49, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords49.checked 24498645516823 = true from checked_of_cells (cells := group23_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, some w2178, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w30216,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w3189, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26185, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w26516, some w4147, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6470, some w5271, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17261, none, none, none, some w1223,
  none, none, none, none, none, none, none, none, none, some w3809
]
private def group23_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 434908985905, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298139030035, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633689377, 23211909921, 0, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23261123091, 27181811619,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36813043284, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164612115, 0,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556
]⟩

private def group23_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24499165610519, group23_pathWords50, 3, [2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group23_pathWords50.checked 24499165610519 = true from checked_of_cells (cells := group23_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3553, some w976, some w3432, some w1134, some w3882, some w11, none, none,
  none, some w2, some w3552, some w975, some w3431, some w1133, none, none, none, none, none, none,
  some w30456, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4639, some w1858,
  some w263, some w178, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6884, none, some w4331, none, none, none,
  some w4171, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w280, none, none, none, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  some w3645, none, none, none, some w11144, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23754, none, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group23_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363335164705, 435025322785, 517884781345, 589574939425, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 363335164690, 435025322770, 517884781330, 589574939410,
  0, 0, 0, 0, 0, 0, 372177977875, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517881281125, 589519103845, 654825427525, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15677821985, 0, 22708462369, 0, 0, 0,
  39819125537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 1450742817, 0, 0,
  0, 2488705825, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1453933075,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group23_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24500776223255, group23_pathWords51, 2, [0, 2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords51.checked 24500776223255 = true from checked_of_cells (cells := group23_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, none, some w30792, some w390, some w147, some w3882, some w11, none, none,
  none, some w3178, none, none, none, none, none, none, none, none, none, none,
  none, some w30791, some w205, some w28, some w2225, some w0, none, none, none, none, some w3866, some w3183,
  some w4640, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5233, none, none, some w4149, none, some w4596,
  some w4607, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w368, none, some w2979, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w471, some w1068, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, some w149, none, some w9134, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23938, none, some w1223,
  some w2872, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12597
]
private def group23_pathWords52 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 0, 457289581105, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298910655250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457289581075, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 384523972900, 436349841700,
  517902840100, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15695696929, 0, 0, 27271865121, 0, 36866335521,
  40930530337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36413194771, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 1737073441, 0,
  2304156449, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1788166675, 0, 2271560211, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504145528
]⟩

private def group23_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24502923706903, group23_pathWords52, 2, [0, 2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords52.checked 24502923706903 = true from checked_of_cells (cells := group23_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, some w147, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1764, some w749, some w290,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17322, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group23_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179185, 32374150177, 36344996641,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450852913, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group23_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨25048384553495, group23_pathWords53, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords53.checked 25048384553495 = true from checked_of_cells (cells := group23_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w19841, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, some w372, none, none, none, none,
  some w80, some w1346, none, none, none, some w399, none, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1554, some w19201, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w17198, none, some w12469,
  none, none, none, none, some w193, some w2531, none, none, none, some w9094, none, none,
  none, none, some w3810, some w12700, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6073, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group23_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 663696515380, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 18630615841, 0, 0, 0, 0,
  40926266145, 45221233441, 0, 0, 0, 18630615826, 0, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40926257460, 45221224756, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542577, 0, 1164413489, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 1164413490, 0, 0,
  0, 0, 2557891634, 2826327090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group23_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651995319, group23_pathWords54, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords54.checked 26697651995319 = true from checked_of_cells (cells := group23_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w460, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w344,
  none, none, some w32326, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26121, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w28978, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w12469,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w24937, some w2166, none, none, none, none, none, none, none, none, some w2431, some w25446,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group23_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 0, 663696511780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17739184291, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 41481031972, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1164413489, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2592564499, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2826326308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group23_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651995223, group23_pathWords55, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords55.checked 26697651995223 = true from checked_of_cells (cells := group23_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, none, some w3853, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, none, some w162, some w3071, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w756, none, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12469,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group23_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413489, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group23_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651995543, group23_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group23_pathWords56.checked 26697651995543 = true from checked_of_cells (cells := group23_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, none,
  some w9490, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, some w15131, some w1286,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w1387, none, some w85, some w1367,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w11542, some w1196, none, none, none, none,
  none, some w720, some w21, none, some w1182, some w11592, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group23_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696315205, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 32383456801, 36946859553,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373949794,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 41481019700, 45507551540, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926057285, 45221024581, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2560823877, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group23_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651997239, group23_pathWords57, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords57.checked 26697651997239 = true from checked_of_cells (cells := group23_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, none, some w3853, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w1620, some w266, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w15361, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w756, none, none, none, none, none, none, none, none, some w1468,
  some w18918, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group23_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373954084, 36946650708, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41481019701, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40973451879, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group23_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651997463, group23_pathWords58, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords58.checked 26697651997463 = true from checked_of_cells (cells := group23_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, none, some w460, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, none, none,
  some w32315, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, some w27428, some w2123,
  some w959, some w41, none, none, some w17, some w399, some w15, none, some w27427, some w1693, some w28640, none,
  none, none, none, some w2741, some w26367, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w18517, some w1109, some w28972, some w1506, none, none, none, none,
  none, some w720, some w21, none, some w28971, some w1676, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, some w17682, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group23_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696257605, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 32383321441, 36946724193,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32383264066,
  36946666818, 40973198658, 0, 0, 0, 0, 17740302755, 22583605411, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383309396, 36946712148, 41481016100, 45507547940, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41481015877, 45507547717, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 2560827751, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group23_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651996183, group23_pathWords59, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords59.checked 26697651996183 = true from checked_of_cells (cells := group23_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, some w460, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w9491, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w1249, some w2498, some w188,
  some w2816, some w41, none, none, some w1518, some w399, some w15, some w1035, some w12955, some w607, some w18919, some w88,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w11543, some w546, none, none, none, none,
  none, some w2118, some w86, none, some w564, some w10340, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, some w14733, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group23_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175105, 32383587361, 36946990113,
  40973521953, 45507564577, 0, 0, 15711228946, 18630615826, 23211909906, 27793174850, 32383587346,
  36946990098, 40973521938, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41481024020, 45507555860, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 2592563986, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group23_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651999263, group23_pathWords60, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords60.checked 26697651999263 = true from checked_of_cells (cells := group23_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, some w2498, some w188,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w254, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group23_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 32383587361, 36946990113,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 32373957954,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group23_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651999287, group23_pathWords61, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group23_pathWords61.checked 26697651999287 = true from checked_of_cells (cells := group23_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, none, some w13439, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w188,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, some w254, none, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14610, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group23_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 0, 663696397345,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 36946990113,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 32373957954,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023969825,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group23_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651999511, group23_pathWords62, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group23_pathWords62.checked 26697651999511 = true from checked_of_cells (cells := group23_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group23_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, some w460, some w11, none, none,
  some w26, some w2, some w136, none, none, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, none, none, none, none, none,
  some w959, some w41, none, none, some w1518, none, none, none, none, none, some w1821, some w88,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w14447, some w23448, none,
  none, none, none, none, some w193, some w2531, none, none, some w17229, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  some w12620, some w17868, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7814
]
private def group23_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 0, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15711228946, 0, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765361, 981951521, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 981951506, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 2557886995, 2826322451, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736023433
]⟩

private def group23_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652003359, group23_pathWords63, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group23_pathWords63.checked 26697652003359 = true from checked_of_cells (cells := group23_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch38 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, some w32324, some w2624, none, none,
  none, some w2, some w136, none, none, none, some w32323, some w2623, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, some w211, none,
  some w32320, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w399, some w5524, none, none, none, some w4807, some w29657,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, some w5031, some w29656, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11058, some w6046, none,
  none, none, some w1615, some w14802, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, some w17671, some w25444, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group24_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 663696462625,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  663696462610, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 663696449845, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630615826, 22657147666, 0, 0,
  0, 40926204690, 45221171986, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 40926191925, 45221159221, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182311186, 1450746642, 0,
  0, 0, 2557891346, 2826326802, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 2557887029, 2826322485, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group24_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652003607, group24_pathWords0, 2, [1, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords0.checked 26697652003607 = true from checked_of_cells (cells := group24_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19837, some w758,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, none, some w18775,
  some w80, some w1346, none, none, some w17, some w399, some w15, some w1550, none, some w1199, some w85, some w1367,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w19025, some w1100, none, none, none, none, none, none,
  some w763, some w23, some w756, some w19195, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group24_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663692063830, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 0, 37098972961,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45221233426, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 41480753989, 45507285829, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45216773206, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group24_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652060727, group24_pathWords1, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords1.checked 26697652060727 = true from checked_of_cells (cells := group24_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w1575,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, none, some w3853, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w1585, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w28965, some w1195, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11191
]
private def group24_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 36946929441,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36946929444, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41480754006, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2740201353
]⟩

private def group24_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652060951, group24_pathWords2, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords2.checked 26697652060951 = true from checked_of_cells (cells := group24_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, some w460, some w11, none, none,
  none, some w2, none, none, none, some w745, some w31988, none, none, none, none, none,
  none, some w859, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w311, some w5627, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w32309, some w789,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26694, none, some w28211,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, some w28209, some w1694, none,
  none, none, none, none, some w1741, some w26688, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w8563, some w928, none, none, none, none, none,
  none, some w720, some w21, some w958, some w28964, some w1241, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1390, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group24_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  655571248450, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 655571908180, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663691142230, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181426801, 0, 37096806001,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  37095957826, 41390925122, 0, 0, 0, 0, 0, 22583675299, 27181283491,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37096617556, 41391584852, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946712421, 41480696389, 45507228229, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45507224662, 0, 0,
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

private def group24_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652027927, group24_pathWords3, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords3.checked 26697652027927 = true from checked_of_cells (cells := group24_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, some w5562,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, some w246, some w3853, some w142,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10079
]
private def group24_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 37102179361,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  36947060034, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2826118230
]⟩

private def group24_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652126487, group24_pathWords4, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords4.checked 26697652126487 = true from checked_of_cells (cells := group24_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w15705, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, none, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w1239, some w19196, none, none, none, none,
  none, some w720, some w21, some w1447, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7272, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group24_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 663693108820, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 0, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40922850900, 45217818196, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36947059269, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309191201, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group24_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652128279, group24_pathWords5, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords5.checked 26697652128279 = true from checked_of_cells (cells := group24_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, none, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group24_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 0, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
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

private def group24_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652191767, group24_pathWords6, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords6.checked 26697652191767 = true from checked_of_cells (cells := group24_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, none, some w460, some w11, none, none,
  some w26, some w2, some w285, some w83, none, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w9481, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, none, none, none, none, none,
  some w959, some w41, none, none, some w1518, none, none, none, none, none, some w1821, some w88,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, some w7762, none,
  none, none, none, none, some w193, some w2531, none, none, some w4532, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  some w14731, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group24_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 0, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15711228946, 0, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 983069729, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 983069714, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 2592555539, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group24_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652257311, group24_pathWords7, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords7.checked 26697652257311 = true from checked_of_cells (cells := group24_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, some w31992, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w32314, some w700,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w281, some w28214,
  some w28970, some w1335, none, none, some w17, some w399, some w203, some w3390, none, some w2340, some w28969, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, some w6141, some w28968, some w1675, none, none, none, none, none, none,
  some w763, some w23, some w1708, some w29654, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9149, some w25438, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group24_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 655575381025,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663694218070, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 32373953569, 37100090401,
  41480901409, 45507433249, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  36946929474, 41480901394, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41480888629, 45507420469, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40923960150, 45218927446, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2557748054, 2826183510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group24_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652257559, group24_pathWords8, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group24_pathWords8.checked 26697652257559 = true from checked_of_cells (cells := group24_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, some w19840, some w208, none, none,
  none, some w2, none, some w83, none, none, some w19839, some w207, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w2498, some w188,
  some w1646, some w19200, none, none, some w17, some w399, some w203, some w3390, some w254, none, some w1621, some w19199,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, some w6141, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w19026, some w1923, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381, some w11207, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group24_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 663694435105,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  663694435090, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 32383587361, 36946990113,
  40924177185, 45219144481, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 32373957954,
  0, 40924177170, 45219144466, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41480888630, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877, 2826318405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group24_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652261399, group24_pathWords9, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords9.checked 26697652261399 = true from checked_of_cells (cells := group24_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, some w905, some w31987, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, none, none,
  some w959, some w41, none, none, some w17, some w399, some w203, some w3390, none, none, none, none,
  none, none, none, none, none, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w1692, some w28639, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, some w631, some w2381, none, none, none,
  none, none, none, none, none, some w12592, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group24_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 655570924630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 0, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650949, 40973182789, 0, 0, 0, 0,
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
  0, 0, 1737110085, 0, 2309165637, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 2318476374, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group24_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652322839, group24_pathWords10, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group24_pathWords10.checked 26697652322839 = true from checked_of_cells (cells := group24_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, none, some w460, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w8724, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, none, none, none, some w302, none, none,
  some w959, none, none, none, none, none, none, some w303, none, none, some w1821, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1947, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9956, none, none,
  none, some w6843, none, none, some w193, none, none, none, none, none, none, some w12515,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group24_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 655571895670, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 0, 0, 0, 27238441761, 0, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 27238441746, 0,
  0, 41481032722, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716785, 0, 0, 0, 1702404897, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 1702404882,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group24_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652519455, group24_pathWords11, 2, [0, 1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords11.checked 26697652519455 = true from checked_of_cells (cells := group24_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, none, some w460, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  some w31986, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w2457, some w31985, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3971, some w26642, none, none,
  some w959, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w720, none, none, some w11495, none, none, none, none, none, none, none,
  none, none, some w756, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, some w6843, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2381, none, none, none,
  none, none, none, none, none, none, some w17680
]
private def group24_pathWords12 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 655570912885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 655570912855, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657147681, 26935337761, 0, 0,
  41481032737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 0, 0, 40973182053, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 1702404897, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2560823878
]⟩

private def group24_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652527639, group24_pathWords12, 2, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords12.checked 26697652527639 = true from checked_of_cells (cells := group24_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, none, some w460, some w11, none, none,
  some w26, some w2, some w285, none, some w624, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w4205, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w41, none, none, some w1518, some w399, some w15, some w1035, some w10170, none, some w1821, some w88,
  none, none, none, none, none, some w755, some w7339, none, some w16, some w465, none, none,
  none, none, some w1919, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w2118, some w86, none, some w282, some w8597, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1055, none, none, none, none, none, none, none, some w2124,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group24_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15711228946, 18630615826, 23211909906, 27793174850, 31763544706,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540131, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390606181, 43776116581, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group24_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656189471, group24_pathWords13, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords13.checked 26697656189471 = true from checked_of_cells (cells := group24_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w627, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, some w27203, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w1619, none, some w85, some w1367,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1356, none, none, none, none, none, none, none, some w927,
  some w35, some w29642, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group24_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508219267105, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 31763703841, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31763704194,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 45131973991, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group24_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656189495, group24_pathWords14, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords14.checked 26697656189495 = true from checked_of_cells (cells := group24_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, some w344,
  none, none, some w3006, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, none, some w6913, none, some w1821, some w88,
  none, none, none, none, none, none, some w7339, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11496, some w2605, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9960, none, none, none,
  some w24010, none, some w398, some w4554, none, none, none, none, none, none, some w24008, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071, some w9183, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group24_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 662272697620, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 0, 31760558466,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40973243751, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981951762, 0, 0, 0,
  1985034882, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 1985030307, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543, 2843874663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group24_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656189519, group24_pathWords15, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords15.checked 26697656189519 = true from checked_of_cells (cells := group24_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5813, some w281, none,
  some w3291, some w141, none, none, some w17, some w399, some w15, some w373, none, none, some w3853, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w2077, none, some w162, some w3071, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w28950, some w1389, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14610, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5496
]
private def group24_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793773601, 32373953569, 0,
  41481032481, 45507564321, 0, 0, 15729124674, 18630615826, 23211909906, 27793175874, 0,
  0, 41481032466, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31763109924, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41475454311, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023969825,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552313191
]⟩

private def group24_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656189719, group24_pathWords16, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords16.checked 26697656189719 = true from checked_of_cells (cells := group24_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, some w730, none, some w624, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w3005, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, none, some w10170, none, some w1821, some w88,
  none, none, none, none, none, none, some w7339, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, none, none,
  some w23991, none, some w398, some w4554, none, none, none, none, none, none, some w12533, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17682, some w5229, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2486
]
private def group24_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 0, 31763544706,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 0, 0,
  1981000066, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 1980926371, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560827751, 2843881831,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736875401
]⟩

private def group24_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656190479, group24_pathWords17, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords17.checked 26697656190479 = true from checked_of_cells (cells := group24_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w422, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w9491, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w372, some w14, none, some w1503, none,
  some w28951, some w5594, none, none, some w1518, some w399, some w15, some w1224, some w12955, some w607, some w18919, some w88,
  none, none, none, none, none, some w755, some w7339, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w4340, none, some w11543, some w546, none, none, none, none,
  none, some w2118, some w86, none, some w564, some w10340, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1055, none, none, none, none, none, none, none, some w2124,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w114,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24162, none, some w10047, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12636
]
private def group24_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 663696384325, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18630615841, 23211909921, 0, 32373957953, 0,
  41475597633, 45502129473, 0, 0, 15711228946, 18630615826, 23211909906, 27180378498, 32383587346,
  36946990098, 40973521938, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 31736824340, 0, 41481024020, 45507555860, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 40926126405, 45221093701, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023956805, 0, 2560827717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2592215911
]⟩

private def group24_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656193551, group24_pathWords18, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords18.checked 26697656193551 = true from checked_of_cells (cells := group24_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w845, some w624, none, some w1277, some w50, none, none, none, some w1369,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w311, some w5627, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  none, some w1204, none, none, some w1518, some w399, some w15, some w10138, some w10170, none, some w1821, some w88,
  none, none, none, some w26169, some w2209, some w755, some w7339, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w8563, some w928, some w3549, none, none, none, none,
  none, some w2118, some w86, some w958, some w4177, some w8631, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1055, none, none, none, none, none, none, none, some w2124,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group24_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 655571908180, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 15711228946, 18630615826, 23211909906, 27180632626, 31763544706,
  0, 41481032722, 45507564562, 0, 0, 0, 18630125731, 23204104611, 27180304803,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37096617556, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946712421, 41392042309, 45502109541, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group24_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656222223, group24_pathWords19, 3, [5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords19.checked 26697656222223 = true from checked_of_cells (cells := group24_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w32299, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w1921, some w29643, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14730
]
private def group24_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 663607277140, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 40837019220, 45131986516, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2592551204
]⟩

private def group24_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656320535, group24_pathWords20, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords20.checked 26697656320535 = true from checked_of_cells (cells := group24_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, none, some w443, none, none, none,
  some w26, some w2, some w5880, some w83, some w624, none, some w1277, some w50, none, none, none, none,
  some w4398, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  some w9481, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, none, some w10170, none, some w1821, some w88,
  none, none, none, none, none, none, some w7339, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  some w14568, none, some w398, some w4554, none, none, none, none, none, none, some w17398, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24743, some w14835, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group24_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 371314559395, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 655571896165, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 0, 31763544706,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  1947445634, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 1947371939, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560827719, 2843881799,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group24_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656451599, group24_pathWords21, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords21.checked 26697656451599 = true from checked_of_cells (cells := group24_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, none, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w260, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w202, some w3150, some w4782, none,
  some w959, some w41, none, none, some w17, some w399, some w203, some w3390, none, none, none, none,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, some w6141, some w1922, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w3411, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11065, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2381, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group24_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 22675039009, 27186996001, 31763630641, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 22675038994, 27186995986, 0,
  0, 0, 0, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390606149, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417192225, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group24_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697656451607, group24_pathWords22, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group24_pathWords22.checked 26697656451607 = true from checked_of_cells (cells := group24_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, none, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w448, none, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, none, none, some w85, some w1367,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, some w3810, some w12700, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group24_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 0, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27793175585, 0, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 40926266130, 45221233426, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891634, 2826327090, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group24_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697660383799, group24_pathWords23, 3, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords23.checked 26697660383799 = true from checked_of_cells (cells := group24_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w354, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9488, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, none,
  some w2344, some w1204, none, none, some w1518, some w399, some w15, some w1224, some w10170, none, some w1821, some w771,
  none, none, none, none, none, some w755, some w7339, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w2118, some w86, none, some w282, none, none, none, none, none, none, none,
  some w2120, some w90, some w19020, some w679, none, none, none, none, none, none, none, some w2124,
  some w657, some w19191, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5772, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group24_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663624959335, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 0,
  41398265153, 43797407041, 0, 0, 15711228946, 18630615826, 23211909906, 27180378498, 31763544706,
  0, 41481032722, 43896951826, 0, 0, 0, 0, 0, 27180304803,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 41476559958, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 40854701415, 45149668711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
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

private def group24_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697664578063, group24_pathWords24, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords24.checked 26697664578063 = true from checked_of_cells (cells := group24_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w483, some w4782, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, none, none, none, some w248, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w720, some w21, none, some w282, none, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9117, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group24_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181750833, 31763630641, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985226801,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group24_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697664578071, group24_pathWords25, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords25.checked 26697664578071 = true from checked_of_cells (cells := group24_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, some w522, none, none, some w7338, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w352, none, some w8584, some w7415, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w756, some w8596, none, none, none, none, none, none, none, some w200,
  some w4003, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6394, some w515, none, some w6073, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14609, none, some w10046, none, none, none, none, none,
  none, none, none, none, some w3263
]
private def group24_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  31761664419, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32373936724, 0, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40973182038, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40973182311, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737109796, 2023371044, 0, 2592564516, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023952982, 0, 2560823894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586912103
]⟩

private def group24_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668772503, group24_pathWords26, 3, [3, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group24_pathWords26.checked 26697668772503 = true from checked_of_cells (cells := group24_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, none, some w319, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w5847, none, none, none, none, none,
  none, some w720, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, some w9124, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7790, none, some w2381, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group24_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40973182548, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 2017813041,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023952965, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group24_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668774423, group24_pathWords27, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group24_pathWords27.checked 26697668774423 = true from checked_of_cells (cells := group24_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, some w188,
  some w19024, some w1750, none, none, some w17, some w399, some w15, some w258, some w3276, none, some w19023, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w2152, some w165, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w19022, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3955, none, some w4544, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8426
]
private def group24_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 36946990113,
  41477825313, 45504357153, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 41477825298, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41477608295, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017813281,
  0, 2554684193, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554467175
]⟩

private def group24_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668776471, group24_pathWords28, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords28.checked 26697668776471 = true from checked_of_cells (cells := group24_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, none, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w17993, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, none, some w3057, some w277, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w3547, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262, none, none, some w2381, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group24_pathWords29 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575186481, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 23205284259, 27181681059,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085, 0, 0, 2560823877, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group24_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668837911, group24_pathWords29, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords29.checked 26697668837911 = true from checked_of_cells (cells := group24_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w15704, some w1516, none, none,
  none, some w2, none, none, some w131, none, some w15703, some w1515, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w19836, some w1937, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, some w5562,
  some w2023, some w19194, none, none, some w17, some w399, some w15, some w258, some w3276, some w246, some w2298, some w29648,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w7290, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group24_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 663645221665,
  728069731105, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  663645221650, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663641732965, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 37102179361,
  40874963745, 45169931041, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  36947060034, 40874963730, 45169931026, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group24_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697668903447, group24_pathWords30, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords30.checked 26697668903447 = true from checked_of_cells (cells := group24_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w460, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w26473, some w3150, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w26472, some w3390, some w3276, none, none, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, some w6141, some w896, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w11065, some w12514, none, none, none, none, none, none, none, none, some w23678, some w14541,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7262
]
private def group24_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23207650081, 27186996001, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23207650066, 27186995986, 31764030226,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37095622501, 41390589797, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417192225, 1699259169, 0,
  0, 0, 0, 0, 0, 0, 0, 1417192210, 1699259154,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737110085
]⟩

private def group24_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697669034519, group24_pathWords31, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group24_pathWords31.checked 26697669034519 = true from checked_of_cells (cells := group24_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, none, none, some w131, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, some w245, some w3277, none,
  none, some w1204, none, none, some w1518, some w399, some w15, some w258, some w3276, none, some w1821, some w88,
  none, none, none, none, none, some w755, some w7339, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w2118, some w86, none, some w282, some w1542, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1055, none, none, none, none, none, none, none, some w2124,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17424, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group24_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  0, 43797407041, 0, 0, 15711228946, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390606181, 43789879141, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985251890, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group24_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697672966671, group24_pathWords32, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords32.checked 26697672966671 = true from checked_of_cells (cells := group24_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2907, none, some w460, some w11, none, none,
  some w26, some w2, some w285, none, some w2834, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, none, none, none, none, none,
  some w959, some w41, none, none, some w1518, none, none, none, none, none, some w1821, some w88,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, some w4746, none,
  none, none, none, none, some w193, some w2531, none, none, some w3644, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  some w14729, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group24_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508292641345, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508292641090, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 0, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15711228946, 0, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 983061537, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 983061522, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 2592424467, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group24_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685549599, group24_pathWords33, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords33.checked 26697685549599 = true from checked_of_cells (cells := group24_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w5803, some w275, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, some w289, none, none, none,
  none, none, none, none, some w319, none, some w3659, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, some w266, some w5847, some w6511, none, none, none, none,
  none, some w720, some w21, none, some w4610, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w8402, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w3381, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783
]
private def group24_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 26379590193, 31768290081, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  31713495459, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 36946650708, 40973182548, 43774277716, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 1985520417,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911
]⟩

private def group24_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685551639, group24_pathWords34, 3, [0, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group24_pathWords34.checked 26697685551639 = true from checked_of_cells (cells := group24_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w32304, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w2806, some w275, some w188,
  some w2816, some w41, none, none, some w17, some w399, some w15, none, some w289, none, some w3680, none,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w28960, some w2550, none, none, none, none,
  none, some w720, some w21, none, some w160, some w2348, none, none, none, none, none, none,
  some w763, some w23, some w28958, some w2303, none, none, none, none, none, none, none, some w927,
  some w2393, some w29649, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17652, some w25434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group24_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663660663655, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 26752865313, 31768290081, 36946990113,
  40973521953, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 41478926628, 45505458468, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41478791478, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40890405735, 45185373031, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2555650919, 2824086375,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group24_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685553687, group24_pathWords35, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group24_pathWords35.checked 26697685553687 = true from checked_of_cells (cells := group24_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, some w2463, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26800, some w275, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, some w289, none, none, none,
  none, none, none, some w5235, none, some w4572, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, some w3541, some w343, none, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1069, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w11139, some w24932, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14673, some w1307, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group24_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27686963761, 31768290081, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 17840834979, 0, 27686963619,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2318562900, 2592433956, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2318550375, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group24_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685615127, group24_pathWords36, 3, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group24_pathWords36.checked 26697685615127 = true from checked_of_cells (cells := group24_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w32305, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26811, some w275, some w5562,
  some w28962, some w2153, none, none, some w17, some w399, some w15, some w5533, some w289, some w246, some w28961, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w581, some w406, some w3663, none, some w2679, some w29650, none, none, none, none,
  none, some w720, some w21, none, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w28959, some w2606, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w10079, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group24_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 663663096100, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27710215201, 31768290081, 37102179361,
  41478943521, 45505475361, 0, 0, 15729124674, 18630615826, 23211909906, 27710293314, 31768290066,
  36947060034, 41478943506, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27256303908, 31768326436, 0, 40892838180, 45187805476, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41478791479, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2826118230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group24_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697685680663, group24_pathWords37, 3, [5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group24_pathWords37.checked 26697685680663 = true from checked_of_cells (cells := group24_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, some w275, none,
  none, some w1204, none, none, some w1518, some w399, some w15, some w1224, some w289, none, some w1821, some w88,
  none, none, none, none, none, some w755, some w7339, none, some w1850, some w93, none, none,
  none, none, some w1919, some w986, some w18439, none, some w584, some w326, none, none, none, none,
  none, some w2118, some w86, none, some w282, none, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w1055, none, none, none, none, none, none, none, some w2124,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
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
private def group24_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 31768290081, 0,
  0, 43797407041, 0, 0, 15711228946, 18630615826, 23211909906, 27180378498, 31768290066,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27256304148, 31768326676, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45501990247, 0,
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
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group24_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697689743887, group24_pathWords38, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group24_pathWords38.checked 26697689743887 = true from checked_of_cells (cells := group24_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, some w460, some w11, none, none,
  some w26, some w2, some w285, none, none, none, some w1277, some w50, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, none, none, none, none, none,
  some w959, some w41, none, none, some w1518, none, none, none, none, none, some w1821, some w88,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w9955, some w12456, none,
  none, none, none, none, some w193, some w2531, none, none, some w9090, none, none, none,
  none, none, some w398, some w4554, none, none, none, none, none, none, none, none,
  some w10030, some w14799, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group24_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 663696523825,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 0, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15711228946, 0, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609651249, 981881889, 0, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 981881874, 0, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 0, 0, 2556772883, 2825208339, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group24_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719104031, group24_pathWords39, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords39.checked 26697719104031 = true from checked_of_cells (cells := group24_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w182, some w5065, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w2463, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w27061, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, none, some w6446, some w277, some w7333, none, some w16, some w465, none, none,
  none, none, some w581, some w22, some w484, some w3541, some w343, some w7416, none, none, none, none,
  none, some w720, some w5256, some w284, some w6494, none, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9997, some w11139, some w5223, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14673, some w24934, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group24_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 434906896945, 490790754865, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 30674422321, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22589901219, 27181681059,
  30674422179, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 31819706660, 37095634516, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 36946650981, 40973182821, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988768036, 2318562900, 2586998356, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2318550375, 2592494631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group24_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719169559, group24_pathWords40, 3, [3, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords40.checked 26697719169559 = true from checked_of_cells (cells := group24_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w32307, some w3739, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w32306, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w720, some w5256, none, some w5026, some w29652, none, none, none, none, none, none,
  some w763, none, some w181, some w3858, none, none, none, none, none, none, none, none,
  some w3675, some w29651, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14563, some w7790, none, some w2068, some w7290, none, none,
  none, none, none, none, some w7264, none, some w612, some w10079, none, none, none, none,
  none, none, none, none, some w8427, some w25436, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group24_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 663680651845, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663678624055, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 31820288581, 0, 40910393925, 45205361221, 0, 0, 0,
  0, 0, 0, 32383247446, 0, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 0, 40908366135, 45203333431, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1752371781, 2023952965, 0, 2557678149, 2826113605, 0, 0,
  0, 0, 0, 0, 2023957590, 0, 2586911830, 2826118230, 0,
  0, 0, 0, 0, 0, 0, 0, 2556772919, 2825208375,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group24_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697719235095, group24_pathWords41, 2, [4, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords41.checked 26697719235095 = true from checked_of_cells (cells := group24_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w1277, some w50, none, none, none, none,
  none, none, some w417, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, none, none, none, some w10170, none, some w1821, some w88,
  none, none, none, none, none, none, some w7339, none, some w1850, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9090, none, none, none,
  some w2427, none, some w398, some w4554, none, none, none, none, none, none, some w12547, none,
  some w611, some w5228, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4976
]
private def group24_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 0, 0, 0, 31763544706,
  0, 41481032722, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540131, 0, 41481032723, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 981881874, 0, 0, 0,
  1988731666, 0, 2557891602, 2826327058, 0, 0, 0, 0, 0,
  0, 2019901731, 0, 2557891603, 2826327059, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019081
]⟩

private def group24_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697723298319, group24_pathWords42, 2, [1, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords42.checked 26697723298319 = true from checked_of_cells (cells := group24_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w30107, some w1, some w3, some w78, none, some w30918, some w1472, some w765, some w13, none, none,
  none, some w2, none, none, none, none, some w764, some w12, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w32747, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w32742, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w505, some w372, some w14, some w448, some w2672, none,
  some w80, some w1346, none, none, some w17, some w399, some w15, none, some w27204, some w2977, some w85, some w1367,
  none, none, none, some w134, some w7859, none, some w10171, some w324, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w6488, some w474, none, none, none, none,
  none, some w720, some w21, none, some w10256, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, some w29668, none, none, none, none, none, none, none, some w927,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10024, some w427, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords43 : PathTable 10 := ⟨#[
  0, 178919986225, 251665994785, 298089816865, 371390559265, 0, 508219263265, 581519517985, 663696524065,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  663696524050, 728121033490, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 724005242215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539734825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15711228961, 18630615841, 23211909921, 27793175585, 31763704097, 0,
  40926266145, 45221233441, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31763703954,
  36344969874, 40926266130, 45221233426, 0, 0, 0, 18630611475, 23211971091, 0,
  31763634339, 36344965539, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39212189541, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45250327638, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188866103, group24_pathWords43, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group24_pathWords43.checked 26698188866103 = true from checked_of_cells (cells := group24_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w109,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w6488, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14469, some w786,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  some w6410, some w12698, none, none, none, none, none, none, none, none, some w6073, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981951777, 1164413217, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 2557891091, 2826326547, 0, 0, 0, 0,
  0, 0, 0, 0, 2592564516, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188866199, group24_pathWords44, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords44.checked 26698188866199 = true from checked_of_cells (cells := group24_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w30744,
  none, none, some w2006, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w3291, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w162, some w3071, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29658, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23413, some w786,
  none, none, none, none, some w772, some w6080, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  some w4546, some w8446, none, none, none, none, none, none, none, none, some w2432, some w9170,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25450
]
private def group24_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 444706460500,
  0, 0, 663696519460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032481, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 40926261540, 45221228836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221228841, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 895977761, 1164413217, 0, 0, 0,
  0, 2557891361, 2826326817, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 2557891619, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2826326820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826326825
]⟩

private def group24_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188866327, group24_pathWords45, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords45.checked 26698188866327 = true from checked_of_cells (cells := group24_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w72, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w15003, some w820, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w134, some w7859, none, some w10171, some w324, some w16, some w465, none, none,
  none, none, some w581, some w22, some w3402, some w266, some w5847, some w474, none, none, none, none,
  none, some w720, some w21, none, some w10256, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  some w17730, none, none, none, none, none, none, none, none, none, some w3381
]
private def group24_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181812273, 31763634737, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23211971091, 0,
  31763634339, 36344965539, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 32383247956, 36946650708, 40973182548, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39212189541, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 2592563731, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586912340
]⟩

private def group24_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188868119, group24_pathWords46, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group24_pathWords46.checked 26698188868119 = true from checked_of_cells (cells := group24_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30309, none, some w59, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w31179, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  some w1531, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w372, some w14, none, none, none,
  some w2816, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w581, none, none, none, some w2152, some w165, none, none, none, none,
  none, none, none, none, some w160, some w2348, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w2869, none, none, none, some w2960, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4963, none, none, none, some w1442, some w7291,
  none, none, none, none, none, none, none, none, some w2381, some w11207, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25443
]
private def group24_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361476159025, 0, 517983327265, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  518233601620, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 663696380485, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630615841, 23211909921, 0, 0, 0,
  40973521953, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 41481023780, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 40926122565, 45221089861, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450746657, 0, 0,
  0, 2592564001, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2557882660, 2826318116, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877, 2826318405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826318121
]⟩

private def group24_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188870167, group24_pathWords47, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords47.checked 26698188870167 = true from checked_of_cells (cells := group24_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w3863,
  some w30325, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, some w211, none,
  some w31773, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, none, none, some w16, some w465, none, none,
  none, none, some w581, none, none, none, some w6488, some w474, none, none, none, none,
  none, none, none, none, some w28287, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23579, some w11074, none, none, none,
  some w12620, some w17868, none, none, none, none, some w4963, none, none, none, some w24539, some w14767,
  none, none, none, none, none, none, none, none, some w2381, some w4550, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 362514387475, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 627395032645, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  0, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 39252948549, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1182306835, 1450742291,
  0, 0, 0, 2557886995, 2826322451, 0, 0, 0, 0,
  1450746660, 0, 0, 0, 2453309284, 2737407844, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188874263, group24_pathWords48, 2, [2, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords48.checked 26698188874263 = true from checked_of_cells (cells := group24_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w97, some w2463, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w4334, some w820, none,
  some w959, some w41, none, none, some w17, some w399, some w15, none, none, none, none, none,
  none, none, none, some w134, some w7859, some w277, some w10171, some w324, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w3541, some w343, some w474, none, none, none, none,
  none, some w720, some w21, some w284, some w6494, some w588, none, none, none, none, none, none,
  some w763, some w23, some w756, none, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5223
]
private def group24_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 655570925140, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181681201, 31763634737, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23211971091, 27181681059,
  31763634339, 36344965539, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 37095634516, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 36946650981, 40973182821, 43774478181, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 0, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586998356
]⟩

private def group24_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188931607, group24_pathWords49, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords49.checked 26698188931607 = true from checked_of_cells (cells := group24_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30560, some w5069, some w107, some w2562, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, some w31751, some w4651, some w32748, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w1831, some w91,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w2145, some w820, some w5562,
  some w418, some w41, none, none, some w17, some w399, some w15, none, none, some w246, some w6942, none,
  none, none, none, some w134, some w7859, some w26704, some w10171, some w28223, some w16, some w465, none, none,
  none, none, some w581, some w22, none, some w2294, some w6488, some w2083, none, none, none, none,
  none, some w720, some w21, some w28222, some w4008, some w189, none, none, none, none, none, none,
  some w763, some w23, some w181, some w3858, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group24_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434909120305, 508218149425, 591152960545, 655577469985,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 595156235860, 627395032660, 724005254740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 663693108310, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181811505, 31763634737, 37102179361,
  41397146657, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  36947060034, 40973591874, 0, 0, 0, 0, 18630611475, 23211971091, 27181820019,
  31763634339, 37197469299, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 36810487380, 39252948564, 45400421972, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 37197264741, 41480819269, 45507351109, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40922850390, 45217817686, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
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

private def group24_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188997143, group24_pathWords50, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords50.checked 26698188997143 = true from checked_of_cells (cells := group24_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30408, some w84, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w3863,
  none, some w30569, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, some w127,
  some w2919, none, none, none, none, none, none, none, some w5, none, some w31772, some w1254,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, some w3150, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1311, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w756, some w2082, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, some w149, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23906, none, none,
  some w14731, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w10061, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316066865, 434991899425, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 434991960595, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 655570913125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 627395032150, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 27186996001, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27186991635,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40973182038, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 1737073441, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737134611, 0, 0, 2592555539, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2735904886, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698189128215, group24_pathWords51, 2, [0, 2, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords51.checked 26698189128215 = true from checked_of_cells (cells := group24_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30670, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, some w155,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w2918, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w6488, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14468, some w7253,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23544, none, none, none, none,
  some w11154, some w17865, none, none, none, none, none, none, none, none, some w24538, some w9161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793639985, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 655570912630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981947425, 1165533985, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1165529619, 0,
  0, 0, 0, 2557821459, 2826256915, 0, 0, 0, 0,
  0, 0, 0, 0, 2453309268, 2737407828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698189390359, group24_pathWords52, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords52.checked 26698189390359 = true from checked_of_cells (cells := group24_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w3863,
  none, none, some w30911, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, some w820, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4783, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w2398, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11040, none,
  none, none, some w14579, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14580, none,
  some w4546, some w8446, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089878035, 0, 0, 508218157075,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 31763634737, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  31763634195, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 843409281, 0, 0, 0, 1985227137,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1985227171, 0, 2557891619, 2826327075, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698190963223, group24_pathWords53, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords53.checked 26698190963223 = true from checked_of_cells (cells := group24_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w30912, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1661, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26703, some w2334, none,
  some w959, some w283, none, none, some w17, some w399, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w7859, none, some w27198, some w324, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w720, some w21, none, some w10256, some w1851, none, none, none, none, none, none,
  some w763, some w23, some w3682, some w192, none, none, none, none, none, none, none, some w927,
  some w170, some w5045, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218157105, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663623976295, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181819953, 31763634225, 0,
  41481032737, 43896951841, 0, 0, 15729124674, 18630615826, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23211971091, 0,
  31763634819, 36344965539, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39212189541, 45400426341, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 41476498518, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 40853718375, 45148685671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2826327081
]⟩

private def group24_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698197254679, group24_pathWords54, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords54.checked 26698197254679 = true from checked_of_cells (cells := group24_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, some w460, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w3863,
  none, none, some w30921, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w245, some w3277, none,
  some w959, some w41, none, none, some w17, some w399, some w15, some w258, some w3276, none, none, none,
  none, none, none, some w134, some w7859, some w26734, some w1742, some w324, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w6488, some w474, none, none, none, none,
  none, some w720, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w763, some w23, some w756, some w3412, none, none, none, none, none, none, none, some w927,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group24_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 508224508435,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27188110113, 31764030241, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27188110098, 31764030226,
  0, 0, 0, 0, 0, 0, 18630611475, 23211971091, 27188171283,
  31764025875, 36344965539, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43798512999, 0,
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

private def group24_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698205643287, group24_pathWords55, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords55.checked 26698205643287 = true from checked_of_cells (cells := group24_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w112, none, some w4651, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w6488, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, some w1008,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23546, none, none, none, none,
  some w14729, some w5792, none, none, none, none, none, none, none, none, some w24528, some w11184,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 1166648097, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166709267, 0,
  0, 0, 0, 2592424467, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 2450761812, 2735904852, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698222420503, group24_pathWords56, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords56.checked 26698222420503 = true from checked_of_cells (cells := group24_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w5069, some w148, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, some w372, none, none, none, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w134, none, none, none, none, some w16, some w465, none, none,
  none, none, none, none, none, none, some w6488, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12456, some w7767,
  none, none, none, none, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23535, none, none, none, none,
  some w10030, some w14799, none, none, none, none, none, none, none, none, some w24537, some w25146,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218149425, 581519448625, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 18630615841, 0, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981881889, 1164485409, 0, 0, 0,
  0, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164481043, 0,
  0, 0, 0, 2556772883, 2825208339, 0, 0, 0, 0,
  0, 0, 0, 0, 2453309012, 2737407572, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698255974935, group24_pathWords57, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords57.checked 26698255974935 = true from checked_of_cells (cells := group24_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w30910, some w1328, some w460, some w11, none, none,
  some w30119, some w2, none, none, none, none, some w31766, some w1103, none, none, none, some w7439,
  none, none, some w30909, some w874, some w184, some w0, none, none, none, none, some w7, none,
  none, none, some w7480, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w32746, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w32741, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w26695, some w2539, none,
  some w959, some w41, none, none, some w1268, some w399, some w15, none, none, none, none, none,
  none, none, none, some w7848, some w12827, some w26691, some w2333, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, some w8564, some w1746, none, none, none, none,
  none, some w720, some w21, none, some w18788, some w1203, none, none, none, none, none, none,
  some w763, some w23, some w756, some w29666, none, none, none, none, none, none, none, some w927,
  some w35, some w29665, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w29661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8446
]
private def group24_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217763985, 581519424145, 663696523825,
  728121033265, 0, 0, 213045962050, 298089816850, 0, 0, 0, 0,
  623752209730, 700507972930, 0, 0, 0, 298089877795, 0, 0, 508217628835,
  581519415715, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 623368500820, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 723990496615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539731225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27181426833, 31763610257, 0,
  41481032737, 45507564577, 0, 0, 13313205570, 18630615826, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630617363, 23211970851, 27181291683,
  31763601827, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 38984513108, 43781748308, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 38960531301, 43790206821, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 45249406038, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 45249348967, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221233177, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327075
]⟩

private def group24_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697920430615, group24_pathWords58, 3, [2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords58.checked 26697920430615 = true from checked_of_cells (cells := group24_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, some w30293, none, none, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  some w31182, none, none, none, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, none, none, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, none, none, some w6144, some w456,
  none, none, none, none, some w26372, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w4577, some w1481, some w28227, some w5847, some w29673, none, none, none, none,
  none, some w191, some w3986, none, some w28332, some w2989, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5783, some w25452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25441
]
private def group24_pathWords59 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 361422694705, 0, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  518234646100, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 0, 0, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 0,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 22588918419, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27794157860, 32366470740, 37198308948, 40973182548, 45251372628, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 39636656709, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2560823911, 2828210791,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826314041
]⟩

private def group24_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698725739031, group24_pathWords59, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group24_pathWords59.checked 26698725739031 = true from checked_of_cells (cells := group24_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, none, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, some w30607,
  none, none, none, none, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, some w31752, some w2918, some w32750,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w28224,
  some w5033, some w29671, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w29655, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, some w7795, some w3647, some w8448, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w25439
]
private def group24_pathWords60 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 435816050980,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 595172935030, 655570912630, 724021953910, 0, 0, 0,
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
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
  0, 0, 0, 0, 0, 37198308439, 40973182039, 45251372119, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45220110649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 2301699159, 2586911831, 2838570071,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826256953
]⟩

private def group24_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698726261271, group24_pathWords60, 2, [5, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords60.checked 26698726261271 = true from checked_of_cells (cells := group24_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, none, none, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  some w30940, none, none, none, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4568, none, some w27223, none,
  some w959, some w41, none, none, some w17, some w121, some w4567, none, some w27222, none, some w6144, some w456,
  none, none, none, none, none, none, none, none, some w16, some w465, none, none,
  none, none, some w156, some w26781, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w3986, none, none, none, none, none, none, none, none, none,
  some w222, some w4168, some w756, some w4385, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, some w612, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25433
]
private def group24_pathWords61 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 0, 0, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  508293624100, 0, 0, 0, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211971361, 0, 31768351521, 0,
  41481032737, 45507564577, 0, 0, 15729124674, 18630611730, 23211971346, 0, 31768351506,
  0, 39636657474, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211880740,
  27257286948, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32389665349, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 37198308438, 40973182038, 45251372118, 0, 0,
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
  0, 0, 0, 0, 2022909014, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2824085817
]⟩

private def group24_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698759291415, group24_pathWords61, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group24_pathWords61.checked 26698759291415 = true from checked_of_cells (cells := group24_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w1773, some w1, some w1697, none, none, some w5069, some w148, some w2312, some w117, none, none,
  none, some w1696, none, none, none, none, none, none, none, none, none, some w3863,
  none, none, none, none, some w184, some w0, none, none, none, none, some w1877, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w1878, none, none,
  none, none, none, none, none, none, none, none, some w1906, none, none, none,
  none, none, none, none, none, none, none, some w1908, some w256, some w1960, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w1754, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w820, some w2122,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9994, some w751, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w6081
]
private def group24_pathWords62 : PathTable 10 := ⟨#[
  0, 156069570865, 251665994785, 298089878305, 0, 0, 508218149425, 581519448625, 634186519585,
  702637560865, 0, 0, 0, 298089878290, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089878035, 0, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371391541540, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444706525765, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 518234645590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 595172935015, 655570912615, 724021953895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539730745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 31763634737, 36344965425,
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
  0, 0, 0, 0, 0, 0, 0, 0, 1985227057,
  2271560241, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2826327081
]⟩

private def group24_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26699262607895, group24_pathWords62, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords62.checked 26699262607895 = true from checked_of_cells (cells := group24_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group24_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w3693, some w1, some w2510, none, none, none, some w6210, some w460, some w11, none, none,
  none, some w2509, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3315, some w184, some w0, none, none, none, none, some w4020, some w30747,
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
  none, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14469, none,
  none, none, none, some w1089, some w193, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w9143, some w12698, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group24_pathWords63 : PathTable 10 := ⟨#[
  0, 156069628465, 251665994785, 298090799905, 0, 0, 0, 595245482545, 663696523825,
  728121033265, 0, 0, 0, 298090799890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  595245482515, 663696523795, 728121033235, 0, 0, 0, 0, 371406287140, 444942455380,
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
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 981951777, 0, 0, 0, 0,
  2306233377, 2557891617, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2539995667, 2826326547, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887993
]⟩

private def group24_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26714831864471, group24_pathWords63, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group24_pathWords63.checked 26714831864471 = true from checked_of_cells (cells := group24_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch39 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group24_seed0, group24_seed1, group24_seed2, group24_seed3, group24_seed4, group24_seed5, group24_seed6, group24_seed7, group24_seed8, group24_seed9, group24_seed10, group24_seed11, group24_seed12, group24_seed13, group24_seed14, group24_seed15, group24_seed16, group24_seed17, group24_seed18, group24_seed19, group24_seed20, group24_seed21, group24_seed22, group24_seed23, group24_seed24, group24_seed25, group24_seed26, group24_seed27, group24_seed28, group24_seed29, group24_seed30, group24_seed31, group24_seed32, group24_seed33, group24_seed34, group24_seed35, group24_seed36, group24_seed37, group24_seed38, group24_seed39, group24_seed40, group24_seed41, group24_seed42, group24_seed43, group24_seed44, group24_seed45, group24_seed46, group24_seed47, group24_seed48, group24_seed49, group24_seed50, group24_seed51, group24_seed52, group24_seed53, group24_seed54, group24_seed55, group24_seed56, group24_seed57, group24_seed58, group24_seed59, group24_seed60, group24_seed61, group24_seed62, group24_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
