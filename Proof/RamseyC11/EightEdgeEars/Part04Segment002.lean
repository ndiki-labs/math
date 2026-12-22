module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment001


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group3_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w8702, some w746, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w12851, some w820, some w837,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, some w4147, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w3405, some w13085, some w474, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, some w588, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9135, some w2433, some w25415,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group3_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 590460560980, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181808177, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181811619,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36409779796, 40704747092, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306486564, 2558144804, 2810783316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group3_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322226199, group3_pathWords0, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords0.checked 22317322226199 = true from checked_of_cells (cells := group3_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, some w59, some w10431, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w9459, none, some w9499, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w12851, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w377, some w15, none, some w254, some w10229, some w3067, none,
  none, none, none, some w134, none, some w4147, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w2544, some w4362, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752
]
private def group3_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 582658111060, 0, 719560193620, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181808177, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36951175460, 39212185172, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420
]⟩

private def group3_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322228247, group3_pathWords1, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords1.checked 22317322228247 = true from checked_of_cells (cells := group3_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w2145, some w820, some w837,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w134, none, some w4147, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2294, some w4362, some w2083, none, none, none, none,
  none, some w638, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181811505, 31763634737, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36810487380, 39212185172, 45400421972, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2268144726, 0, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322355223, group3_pathWords2, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords2.checked 22317322355223 = true from checked_of_cells (cells := group3_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w147, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w820, some w837,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w134, none, some w1311, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, some w2217, none, none, none, none, none, none,
  some w693, some w471, some w4364, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, some w14798, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group3_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 43774478149, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 2810782806, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group3_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322486295, group3_pathWords3, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords3.checked 22317322486295 = true from checked_of_cells (cells := group3_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells4 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, some w17785, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12597, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group3_pathWords4 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 2737068406, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504145528,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group3_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22321080320535, group3_pathWords4, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords4.checked 22321080320535 = true from checked_of_cells (cells := group3_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w1605, none, none, some w76, none, some w13, none, none,
  none, some w625, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12750, some w488, some w11273, some w3148, some w15059, some w902, some w914,
  some w80, some w982, none, none, some w17, some w11272, some w3147, none, some w917, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w12835, some w4338, none, some w4597, none, none, none, none, none, none,
  none, some w12890, some w532, some w4598, some w4801, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w250, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords5 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 371925333025, 0, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298123240210, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754475057, 15728006177, 18632647457, 23245333281, 28327949345, 32369885985, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18632647442, 23245333266, 0, 32369885970,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23244452132,
  28327948580, 0, 36884328740, 0, 0, 0, 0, 0, 0,
  0, 28313850437, 31837065797, 36903785029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22325375287863, group3_pathWords5, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords5.checked 22325375287863 = true from checked_of_cells (cells := group3_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5601, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  some w72, some w8702, some w746, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12750, some w488, some w11273, some w3148, none, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w11272, some w3147, none, none, none, none, none,
  none, none, none, none, some w11292, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w12835, some w4338, some w2675, some w4597, some w13085, none, none, none, none, none,
  none, some w12890, some w532, some w4598, some w4801, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w23749, none, none, some w10020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w9135, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group3_pathWords6 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361424779825, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  517982987860, 590460560980, 654885070420, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754475057, 15728006177, 18632647457, 23245333281, 0, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632647442, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22589048739, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23244452132,
  28327948580, 32651683412, 36884328740, 40704747092, 0, 0, 0, 0, 0,
  0, 28313850437, 31837065797, 36903785029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1452778273, 0, 0,
  2305270561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2306486564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group3_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22325375289879, group3_pathWords6, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords6.checked 22325375289879 = true from checked_of_cells (cells := group3_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, some w59, some w10431, some w388, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12750, some w488, some w11273, some w3148, none, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w11272, some w3147, none, some w254, some w10229, some w3067, none,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w12835, some w4338, none, some w2544, none, some w165, none, none, none, none,
  none, some w12890, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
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
private def group3_pathWords7 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754475057, 15728006177, 18632647457, 23245333281, 0, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18632647442, 23245333266, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23244452132,
  28327948580, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 28313850437, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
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

private def group3_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22325375291927, group3_pathWords7, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords7.checked 22325375291927 = true from checked_of_cells (cells := group3_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12750, some w488, some w11273, some w3148, some w12851, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w11272, some w3147, none, none, none, none, none,
  none, none, none, some w134, none, some w4147, some w297, some w362, some w16, some w381, none, none,
  none, none, some w12835, some w4338, some w15141, some w4597, some w4362, some w474, none, none, none, none,
  none, some w12890, some w532, some w4598, some w4801, some w588, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w10020, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9135, none, some w7818,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords8 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754475057, 15728006177, 18632647457, 23245333281, 27181808177, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632647442, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23244452132,
  28327948580, 32800675412, 36884328740, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 28313850437, 31837065797, 36903785029, 40393445957, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2305270561, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306486564, 0, 2737403476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22325912158743, group3_pathWords8, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords8.checked 22325912158743 = true from checked_of_cells (cells := group3_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w5617, none, some w117, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w3148, none, some w27475, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w3147, none, none, some w7917, none, some w456,
  none, none, none, none, none, none, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w4338, none, some w4597, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, some w4801, some w29613, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group3_pathWords9 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23245333281, 0, 32809309217, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23245333266, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  28327948580, 0, 36884328740, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 40393445957, 44939022917, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group3_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22309269160471, group3_pathWords9, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords9.checked 22309269160471 = true from checked_of_cells (cells := group3_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells10 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17515
]
private def group3_pathWords10 : PathTable 10 := ⟨#[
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
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271547956
]⟩

private def group3_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437607, group3_pathWords10, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords10.checked 22437044437607 = true from checked_of_cells (cells := group3_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells11 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, some w2654, some w996,
  none, none, none, none, none, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, none,
  none, some w4759, none, none, none, none, none, none, none, none, none, some w5227
]
private def group3_pathWords11 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 980833313, 1164419873, 0, 0, 0,
  0, 0, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 0, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group3_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437783, group3_pathWords11, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords11.checked 22437044437783 = true from checked_of_cells (cells := group3_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w19723, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1644, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w2297, none, some w176, none, none,
  none, none, some w264, some w168, some w352, some w18773, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w159, some w1674, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, some w3129, none, none,
  none, none, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25392
]
private def group3_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591218942260, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373949729, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36951183891, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36951183924, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36408734806, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 1164419858, 0, 0,
  0, 0, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808422708
]⟩

private def group3_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437671, group3_pathWords12, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords12.checked 22437044437671 = true from checked_of_cells (cells := group3_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w147, some w614, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w25,
  none, some w3078, none, some w28, none, some w0, none, none, none, none, some w7, some w344,
  none, some w10440, some w3197, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w4764, some w209, some w14, some w15045, some w1690, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w7932, some w10277, some w1132,
  none, none, none, some w158, some w111, none, some w11380, some w9330, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w583, none, none, none, none, none, none, none,
  some w479, some w471, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215
]
private def group3_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591218950705, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690744595, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 591218938660, 654820063780, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13599536721, 18630613537, 23211909921, 27793171537, 32373941329, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884179, 36951183651, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36409779286, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196
]⟩

private def group3_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044437591, group3_pathWords13, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords13.checked 22437044437591 = true from checked_of_cells (cells := group3_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w265, some w3878, some w1658, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1673, some w3162,
  some w11492, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w158, some w111, none, some w2674, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w2544, some w11493, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group3_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517981943380, 591218807380, 654884025940, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373957921, 36410119201,
  40930338081, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32373884259, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36951175460, 40930338084, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group3_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044441751, group3_pathWords14, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords14.checked 22437044441751 = true from checked_of_cells (cells := group3_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w3, some w137, none, none, some w76, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w75, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, none, some w31957, none, none, none, none, none, none, some w66, some w1405, none,
  some w7489, none, none, none, none, none, none, none, some w4852, none, some w31956, none,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, none, some w7385,
  some w80, some w1275, none, none, some w11253, some w359, some w15, none, none, some w7384, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w27847, some w10276, none, none, none, none, none,
  none, some w752, some w169, some w13001, some w1767, none, none, none, none, none, none, none,
  some w1847, some w27846, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w10283, none, none, none, none, none, none, none, none, none, some w2171, some w8593,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w5767, none, none, none, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12501, none, none, none, some w5221, none,
  none, none, none, none, none, none, none, none, some w24737
]
private def group3_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298089816865, 362514326305, 0, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 0, 654884025700, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 654884025670, 0, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 0, 36951180065,
  40926266145, 45507560225, 0, 0, 14300973474, 18916942610, 23211909906, 0, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36408735076, 40930251604, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36408734821, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36408735046, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373881447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506812536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1416078113, 0, 0,
  0, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450844468, 0, 0, 0, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558140725
]⟩

private def group3_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044445991, group3_pathWords15, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group3_pathWords15.checked 22437044445991 = true from checked_of_cells (cells := group3_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, none, some w1028, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w6213, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w1540, some w15, some w6456, none, some w1903, some w124, some w88,
  none, none, none, some w5518, some w111, some w3655, none, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w13003, some w18906, none, none, none, none, none,
  none, some w675, some w86, some w958, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, some w24328, some w8434, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group3_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 654885131860, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 23211909906, 27180632482, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 17556871715, 23211909651, 27180632483,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36409841236, 40930252372, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712421, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 2275546708, 2558145044, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group3_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044471311, group3_pathWords16, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords16.checked 22437044471311 = true from checked_of_cells (cells := group3_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w994, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w448, none, some w837,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1725, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w14702, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413
]
private def group3_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434923674145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793175585, 0, 36951184417,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182729634, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2558145569, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696
]⟩

private def group3_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044568631, group3_pathWords17, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group3_pathWords17.checked 22437044568631 = true from checked_of_cells (cells := group3_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w158, some w111, some w2537, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w4809, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w12591, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417, some w10033, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500
]
private def group3_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40930316884, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309448993, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222, 2557678166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200
]⟩

private def group3_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044568727, group3_pathWords18, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords18.checked 22437044568727 = true from checked_of_cells (cells := group3_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, none, some w1707,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1725, none, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1522, some w10276, none, none, none, none, none,
  none, some w752, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, some w250, none, none, none, none, none, some w3129, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17590
]
private def group3_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 0, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 0,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945753684, 40930251604, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309449012
]⟩

private def group3_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044568871, group3_pathWords19, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords19.checked 22437044568871 = true from checked_of_cells (cells := group3_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w158, some w111, some w2537, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w7272, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9139, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group3_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309191201, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309435684, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group3_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044570647, group3_pathWords20, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords20.checked 22437044570647 = true from checked_of_cells (cells := group3_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w66, none, some w547,
  none, some w154, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, none, none, some w15198,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, some w1387, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w15305, none, none, none,
  none, none, some w264, some w168, some w582, some w10251, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w18771, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w5835,
  some w167, none, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w5501, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group3_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 0, 0, 36409988641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 32373949794,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40930272579, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36951171380, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36951171909, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587121185, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group3_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044570663, group3_pathWords21, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords21.checked 22437044570663 = true from checked_of_cells (cells := group3_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w7478, some w388, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w265, some w426, some w1658, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, none, some w3162,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w11456, some w3067, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w2544, some w11489, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w7925,
  some w35, none, none, none, none, none, none, none, none, none, some w10287, some w37,
  none, none, none, none, none, none, none, none, none, some w10313, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9139, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group3_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591215875105, 654885409825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591129704020, 654884025940, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 0, 36410119201,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36950992194, 40930338114, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36951175460, 40930260564, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41377162104, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559303049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309435684, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group3_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044572695, group3_pathWords22, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords22.checked 22437044572695 = true from checked_of_cells (cells := group3_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w994, none, some w76, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w75, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, none, none, none, none, none, none, none, some w66, some w1405, some w5343,
  some w7489, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, some w340, some w14, none, none, some w7385,
  none, none, none, none, none, some w359, some w15, none, none, some w7384, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, some w1522, none, none, none, none, none, none,
  none, none, none, some w13030, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  some w5767, none, none, some w250, none, none, none, none, none, some w3129, some w9101, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12501, none, none, some w6063, none, none,
  none, none, none, none, none, none, none, some w10016
]
private def group3_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434923674145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 18916942625, 23211909921, 0, 0, 36951180065,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  36951180050, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 36945753684, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36945753669, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 1416078113, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164419858, 1416078098, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450844468, 0, 0, 2309191252, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925
]⟩

private def group3_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044576807, group3_pathWords23, 2, [0, 1, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords23.checked 22437044576807 = true from checked_of_cells (cells := group3_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  none, some w311, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w3001, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w51, some w203, some w692, none, some w1903, some w124, some w88,
  none, none, none, some w158, some w1120, some w1789, none, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w2296, some w928, none, none, none, none, none,
  none, some w675, some w86, some w4164, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17357, none, some w1295,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17530, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group3_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 22675038994, 27186993714, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946712389, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699193363, 0, 2271559971, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275546198, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group3_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044732431, group3_pathWords24, 3, [2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group3_pathWords24.checked 22437044732431 = true from checked_of_cells (cells := group3_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w614, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2251, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w158, some w1120, some w1789, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1226, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w5778, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group3_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27186993697, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2309190689, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group3_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044830743, group3_pathWords25, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group3_pathWords25.checked 22437044830743 = true from checked_of_cells (cells := group3_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w1606, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w414, some w274, some w14, some w302, none, some w6486,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group3_pathWords26 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group3_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437044961847, group3_pathWords26, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords26.checked 22437044961847 = true from checked_of_cells (cells := group3_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w15518, some w8004, some w15548, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w5316,
  some w744, some w5607, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w8704,
  some w7489, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w8053, none, none, none, none,
  none, none, none, none, none, none, some w8070, none, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1899, some w18126, some w7312, some w14995, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23408, some w4305,
  some w1786, some w9110, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23572, some w14513, some w23810, none, none,
  none, none, none, none, none, none, some w12501, some w17363, none, none, none, none,
  none, none, none, none, none, some w23913
]
private def group3_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 302116348465, 362514326065, 430965367345, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 302116348435, 362514326035, 430965367315, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129691765, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14050433569, 18882271777, 22657145377, 26935335457, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 879065633, 1165531681, 1450744353, 1702402593, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1180148243, 1416077843,
  1683464723, 0, 0, 0, 0, 0, 0, 0, 0,
  1450844468, 1702502708, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738675013
]⟩

private def group3_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162167063079, group3_pathWords27, 2, [0, 2, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords27.checked 22162167063079 = true from checked_of_cells (cells := group3_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, none, some w6486,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, none, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, some w1522, some w1226, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435
]
private def group3_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36945753684, 41373890132, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808
]⟩

private def group3_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437045092903, group3_pathWords28, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords28.checked 22437045092903 = true from checked_of_cells (cells := group3_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w8705, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w202, some w302, none, some w6486,
  some w80, some w973, none, none, some w183, some w273, some w203, some w303, none, some w6485, some w85, some w993,
  none, none, none, some w1052, some w1120, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w3282, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group3_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 22675039009, 27238441761, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 22675038994, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group3_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437045223975, group3_pathWords29, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords29.checked 22437045223975 = true from checked_of_cells (cells := group3_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w753, some w10373, some w314, none, none, some w1363, some w147, some w13420, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w3706,
  none, none, some w215, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, none, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12755, some w26024, some w209, some w2490, some w26705, some w11353, some w837,
  some w79, some w41, none, none, some w11255, some w3143, some w2489, none, none, none, none, none,
  none, none, none, some w158, some w111, none, some w2671, some w2297, some w16, some w176, none, none,
  none, none, some w3826, some w2888, some w15143, some w12968, some w28933, some w1130, none, none, none, none,
  none, some w12885, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w12961, none, some w13156, some w2991, none, none, none, none, none, none, none, none,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w13153, some w2680,
  none, none, none, none, none, none, none, none, none, some w13204, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281
]
private def group3_pathWords30 : PathTable 10 := ⟨#[
  0, 156069697585, 243109614625, 298091905825, 0, 0, 508218218545, 591218950705, 662034610225,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 445225570900,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040809521, 15194350881, 18630613537, 23213998881, 27181873201, 31762061361, 36951184417,
  40926265905, 45507564577, 0, 0, 15194350914, 18630744114, 23213998866, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  31763638659, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23213998884,
  27826598180, 32908710484, 35184604756, 41465090644, 43507021396, 0, 0, 0, 0,
  0, 27826598181, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908710486, 0, 41465090646, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41463128376, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934763401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164
]⟩

private def group3_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162174919319, group3_pathWords30, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group3_pathWords30.checked 22162174919319 = true from checked_of_cells (cells := group3_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, none, none, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w2490, some w8489, some w10169, some w1707,
  some w80, some w141, none, none, some w183, some w3143, some w2489, none, some w1871, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w12968, some w10276, some w1130, none, none, none, none,
  none, some w752, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5221
]
private def group3_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 0, 0, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23213998881, 27182791201, 31762979361, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630744114, 23213998866, 0, 31763696034,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 35184604756, 40930251604, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558140724
]⟩

private def group3_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162174919463, group3_pathWords31, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group3_pathWords31.checked 22162174919463 = true from checked_of_cells (cells := group3_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, none, some w8019, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w11276, some w2490, some w11323, some w10163, some w6486,
  some w80, some w973, none, none, some w183, some w11275, some w2489, some w11322, some w1871, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, some w12968, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group3_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 0, 443794627105, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18650596129, 23213998881, 27240530721, 31477766689, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 18650596114, 23213998866, 27240530706, 31763696034,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 35184604756, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group3_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162175443495, group3_pathWords32, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords32.checked 22162175443495 = true from checked_of_cells (cells := group3_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4837, none, some w132, some w147, some w4034, some w11, none, none,
  none, some w2, none, none, some w131, none, some w4033, none, none, none, none, some w25,
  some w3703, none, some w921, some w28, some w15665, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w5251, some w3061, some w5551,
  some w18862, some w41, none, none, some w17, some w51, some w15, some w5805, some w708, some w5550, some w11476, none,
  none, none, none, some w158, some w111, some w6116, some w2020, some w15154, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w7900, some w583, some w734, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9982, none, none, none,
  some w11171, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group3_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371423986225, 0, 508224447265, 591218950705, 653999448865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  653999448850, 0, 0, 0, 0, 298089816595, 371423986195, 0, 508224446995,
  591218950675, 653999448595, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27187979041, 31764027937, 35524158241,
  40874965537, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27187979026, 31764027954,
  35524158226, 40874965554, 0, 0, 0, 0, 18630613539, 23211909651, 27826602515,
  31764027939, 35524157971, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 35468322661, 40930316869, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450721811,
  0, 0, 0, 2591572499, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group3_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437061214743, group3_pathWords33, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords33.checked 22437061214743 = true from checked_of_cells (cells := group3_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w367, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w366, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, some w2514, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w7878, some w10199, some w1707,
  some w80, some w141, none, none, some w183, some w51, some w15, some w7877, some w10198, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, some w1158, none, some w10266, none, none, none,
  none, none, some w264, some w11326, some w2256, some w11398, some w13097, none, none, none, none, none,
  none, some w752, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, some w1793, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w1895, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23845, none, none, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17677
]
private def group3_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 445225714465, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 445225714450, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 654285873460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27826606881, 32908854049, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27826606866, 32908854034,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40892867091, 0, 0, 0, 0, 0, 23211909684,
  27254202676, 31768289844, 35810582836, 40892867124, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1736786721, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387700, 0, 0, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558141270
]⟩

private def group3_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437077992231, group3_pathWords34, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords34.checked 22437077992231 = true from checked_of_cells (cells := group3_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w367, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w366, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6545,
  some w633, some w426, some w2514, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w6883, some w7843, some w14926, some w14, some w15018, some w10199, some w526,
  some w80, some w2153, none, none, some w183, some w14925, some w15, some w15017, some w10198, some w3283, some w85, some w2173,
  none, none, none, some w158, some w111, none, some w1158, none, some w10266, none, none, none,
  none, none, some w264, some w11326, some w2256, some w11398, some w13097, none, none, none, none, none,
  none, some w308, some w169, some w1218, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w6943, some w161,
  none, none, none, none, none, none, none, none, none, some w6952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w250, some w5497, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24233, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806
]
private def group3_pathWords35 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 445225714465, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 445225714450, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443206506580,
  508292636980, 591129704020, 654285873460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434026801, 14870420001, 18666386209, 23211909921, 27256320801, 32908854049, 36344969761,
  40926266145, 45505475361, 0, 0, 14049315234, 18666386194, 23211909906, 27256320786, 32908854034,
  36951184434, 40926266130, 45505475346, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40892867091, 0, 0, 0, 0, 0, 23211909684,
  27254202676, 31768289844, 35810582836, 40892867124, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373890136, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506951561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560481, 2555802401, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2238161460, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352
]⟩

private def group3_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437078123047, group3_pathWords35, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords35.checked 22437078123047 = true from checked_of_cells (cells := group3_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w367, none, some w76, none, some w13, none, none,
  none, none, none, some w366, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w6546,
  some w633, none, some w2514, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w1282, some w18328, some w10199, some w6486,
  some w80, some w973, none, none, some w183, none, none, some w26943, some w10198, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, some w10266, none, none, none,
  none, none, some w1599, some w11326, some w8503, some w11398, some w28522, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w1793, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, some w1895, none, some w250, none, none, none, none, none, none, none, some w5209,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group3_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 445225714465, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 445225714450, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 443868127540,
  508292636980, 0, 654285873460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23211909681, 27741758001, 32908854049, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 0, 27826607154, 32908854034,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 40892867091, 0, 0, 0, 0, 0, 23498203444,
  27254202676, 31551267124, 35810582836, 40894079284, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 1736786721, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 1736786706,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group3_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22162200609319, group3_pathWords36, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords36.checked 22162200609319 = true from checked_of_cells (cells := group3_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w9425, none, some w1028, some w228, some w50, none, none, none, some w25,
  some w1589, some w11663, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w8700, some w6213, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, some w18268, some w2444, some w1903, some w124, some w88,
  none, none, none, some w678, some w111, some w12850, some w2443, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w13003, some w18906, some w1588, none, none, none, none,
  none, some w675, some w86, some w18656, some w1726, some w1203, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, none,
  none, some w12690, none, none, none, none, none, none, none, none, none, some w25408
]
private def group3_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434892208690, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434892208675, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 588732069460, 654885131860, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 27180763042, 31763569202,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27180763043,
  31763569187, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36409841236, 40930252372, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36795754341, 40930320709, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 0, 0, 2808430883, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2810779220
]⟩

private def group3_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437312873999, group3_pathWords37, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords37.checked 22437312873999 = true from checked_of_cells (cells := group3_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  none, some w8700, none, some w461, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w31500, some w978, some w3885,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  none, none, none, none, none, some w683, some w203, some w4774, some w2444, some w1903, some w124, some w88,
  none, none, none, some w678, some w1120, some w4335, some w2443, some w1744, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w11429, some w11460, some w1588, none, none, none, none,
  none, some w675, some w86, some w27886, some w1726, some w5289, none, none, none, none, none, none,
  some w725, some w1551, some w4370, some w6954, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17357, none, none,
  none, some w12690, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25407
]
private def group3_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588732069460, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 588732068950, 654885131350, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 22675038994, 27186991410, 31763569202,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22675038739, 27186991395,
  31763569187, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36795217492, 38976255572, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36795754309, 40930320709, 43790206789, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 43513312342, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699193363, 0, 0, 0, 2808430883, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810778710
]⟩

private def group3_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22437313135119, group3_pathWords38, 3, [2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords38.checked 22437313135119 = true from checked_of_cells (cells := group3_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5885, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, some w26665, some w1901, some w1707,
  some w80, some w141, none, none, some w183, some w121, some w15, some w7863, none, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w7371, some w10276, some w1036, none, none, none, none,
  none, some w752, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, some w3129, none, none,
  none, none, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3139
]
private def group3_pathWords39 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434925763105, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 27172305441, 31763700257, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 27182860194, 0,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36828771924, 40930251604, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 1164419858, 0, 0,
  0, 0, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222772
]⟩

private def group3_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118179623, group3_pathWords39, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords39.checked 22438118179623 = true from checked_of_cells (cells := group3_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w5885, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w19661, some w746, some w19911, none, none, none, none, none, some w66, none, some w547,
  none, some w154, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w5819, some w15198,
  some w80, some w449, none, none, some w183, some w121, some w15, some w7863, some w1387, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w15305, none, none, none,
  none, none, some w264, some w168, some w1481, some w10251, some w5846, some w1196, none, none, none, none,
  none, some w308, some w169, some w18771, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w5501, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group3_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434925763105, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 582659155540, 654885070420, 719561238100, 0, 0, 0, 0, 0,
  444690731845, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 32366679585, 36409988641,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182860194, 32373949794,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 40930272579, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366470740, 36951171380, 40930322004, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36951171909, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587121185, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group3_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118181415, group3_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords40.checked 22438118181415 = true from checked_of_cells (cells := group3_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w5885, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w5341, some w1658, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w15, some w7863, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w10224, some w11489, some w1036, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w5781, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5221, some w25422,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group3_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434925763105, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 589235385940, 654884025940, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 27182860194, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36408735316, 40930260564, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557884961, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558140724, 2810787412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group3_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118183463, group3_pathWords41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords41.checked 22438118183463 = true from checked_of_cells (cells := group3_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30380, some w5885, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, some w1405, some w31517,
  some w7489, some w5089, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w116, some w1319, some w26638, some w1901, some w7385,
  some w80, some w1275, none, none, some w183, some w121, some w1412, some w7863, none, some w7384, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w308, some w169, some w27928, some w1767, some w5856, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25421
]
private def group3_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 370501253665, 434925763105, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 589235385925, 654884025445, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630611745, 22657143585, 26903869985, 31763700257, 36951180065,
  40926266145, 45507560225, 0, 0, 14049315234, 18630611730, 22657143570, 27182860194, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36828771909, 40930251589, 43546867269, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2810786917
]⟩

private def group3_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22163240280615, group3_pathWords42, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords42.checked 22163240280615 = true from checked_of_cells (cells := group3_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells43 : List (Option (WordWitness 10)) := [
  none, none, some w166, some w697, none, none, none, some w31518, none, some w2469, none, none,
  some w5600, none, none, some w30541, none, some w1028, none, some w50, none, none, none, some w25,
  none, some w30540, none, some w1135, none, some w56, none, none, none, none, some w5058, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w4841, none, none,
  none, none, none, none, none, none, none, none, some w4853, some w13379, some w31959, some w13474,
  none, none, none, none, none, none, none, some w4856, none, none, none, none,
  none, none, none, none, none, none, some w5352, some w446, none, none, none, none,
  none, none, none, none, none, some w5629, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, some w1282, none, none, none,
  some w28321, none, none, none, some w613, some w121, some w26362, none, some w7340, some w1903, some w124, some w88,
  none, none, none, some w158, some w111, none, some w6118, some w1744, some w123, some w93, none, none,
  none, none, some w656, some w5537, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w773, some w5548, some w15202, some w28612, some w15435, none, none, none, none, none, none,
  some w832, some w27849, some w4370, some w15434, none, none, none, none, none, none, none, some w870,
  some w6495, some w795, none, none, none, none, none, none, none, none, some w972, some w6508,
  none, none, none, none, none, none, none, none, none, some w15427, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group3_pathWords43 : PathTable 10 := ⟨#[
  0, 0, 217592587585, 298089816625, 0, 0, 0, 589260350785, 0,
  696749876545, 0, 0, 211617810850, 0, 0, 434885986210, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 298089816595, 0, 434884999315, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390554900, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982065750, 582659216470, 654884148310, 719561299030, 0, 0, 0,
  0, 0, 0, 0, 591131657575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662013499000, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696611334025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 23211909681, 0, 0, 0,
  39504536897, 0, 0, 0, 15442793490, 18630611730, 22569125794, 0, 31763544482,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 0,
  31763540627, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793171220, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27792712005, 32373879109, 36416201029, 40930259269, 44972581189, 0, 0, 0,
  0, 0, 0, 32366531670, 36408857686, 40930251862, 44972577878, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41375843687, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43538208376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group3_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22163240272399, group3_pathWords43, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group3_pathWords43.checked 22163240272399 = true from checked_of_cells (cells := group3_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w9468, some w525, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w6902, some w1901, some w6136,
  some w80, some w7987, none, none, some w183, some w121, some w15, some w1550, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w308, some w169, some w10249, some w1767, some w1100, none, none, none, none, none, none,
  some w336, some w1674, some w1175, some w1875, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w11143, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group3_pathWords44 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591214490710, 654884025430, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182860065, 31763700257, 36830537505,
  40926266145, 45420472097, 0, 0, 14049315234, 18630611730, 23211909906, 27182930034, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36950905669, 40930251589, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2470799137, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group3_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118244903, group3_pathWords44, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords44.checked 22438118244903 = true from checked_of_cells (cells := group3_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w31516, some w525, some w4039,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, some w1216, some w1901, some w526,
  some w80, some w449, none, none, some w183, some w121, some w203, some w1232, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w308, some w169, some w27918, some w1767, some w6163, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w6165, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, none, some w6409, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w25420, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group3_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 589235385430, 654884025430, 696113460310, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 27186991905, 31763700257, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 22675038994, 27186991890, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211589, 40930251589, 43507091269, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43546866774, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  0, 2557753889, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2810786902, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group3_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118441511, group3_pathWords45, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords45.checked 22438118441511 = true from checked_of_cells (cells := group3_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w5885, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w116, some w26390, some w15024, some w1901, some w6486,
  some w80, some w973, none, none, some w183, some w121, none, some w7863, none, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, none, none, none, none,
  none, none, some w1599, some w168, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w5854, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4116,
  none, some w2425, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17363, none, some w24371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group3_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434925763105, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630611745, 22608902689, 27737168417, 31763700257, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 18630611730, 0, 27182860194, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43507091286, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165529889, 0, 1702400801, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702502708, 0, 2301798228, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group3_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22163240796711, group3_pathWords46, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords46.checked 22163240796711 = true from checked_of_cells (cells := group3_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30562, none, some w5617, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, some w116, none, none, none, some w837,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, none, none, some w1159, none, some w92, none, none,
  none, none, none, none, none, some w7371, none, some w1036, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, some w996,
  none, none, none, some w751, none, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, some w17534, none, some w17862,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434909972785, 0, 589391352865, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 18630611745, 0, 0, 0, 36951184417,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 0,
  0, 36951184419, 0, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 36828771924, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 1164419873, 0, 0, 0,
  2271560241, 0, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 2276012324, 0, 2810786084, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438118179351, group3_pathWords47, 2, [0, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords47.checked 22438118179351 = true from checked_of_cells (cells := group3_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w439, some w4833, some w3, none, some w30564, some w627, some w76, some w485, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w664,
  none, none, none, none, none, none, none, none, none, none, some w2222, none,
  none, some w31229, some w62, some w659, none, none, none, none, none, some w1856, none, none,
  none, none, none, none, none, none, none, none, some w1714, none, some w1717, none,
  none, none, none, none, none, none, none, none, none, some w325, none, none,
  none, none, none, none, none, none, some w212, none, none, none, none, none,
  none, none, none, none, none, some w1023, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w12852, some w5816, some w9331,
  some w80, some w2764, none, none, some w12763, some w121, some w15, some w26722, some w1619, some w3283, some w85, some w204,
  none, none, none, some w4769, some w3269, none, none, none, none, none, none, none,
  none, none, some w12831, some w12883, none, some w7361, some w1345, some w326, none, none, none, none,
  none, some w12884, some w12960, some w27522, some w13155, some w1603, none, none, none, none, none, none,
  some w15142, none, some w19017, some w13207, none, none, none, none, none, none, none, none,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w15357, some w13205,
  none, none, none, none, none, none, none, none, none, some w15429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w2163, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17725, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group3_pathWords48 : PathTable 10 := ⟨#[
  0, 174390137905, 224789174305, 298089816865, 0, 434925893665, 508219267105, 591218950945, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298091905555, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371423977780, 0,
  0, 558674638420, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  445225505605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526538323030, 0, 663440405590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 663410192680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958432905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27182921761, 31763699745, 36951184433,
  40926266145, 43827755041, 0, 0, 14049323394, 18630611730, 23211909906, 27182868354, 31763704194,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630744099, 23213998611, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23213998644,
  27826594100, 0, 34917217876, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27826594629, 32908645189, 34917164901, 41465025349, 45417138021, 0, 0, 0,
  0, 0, 0, 32908653654, 0, 41465033814, 44965114966, 0, 0,
  0, 0, 0, 0, 0, 0, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41463137064, 44934902056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934902409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891633, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591564084, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group3_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300683420199, group3_pathWords48, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group3_pathWords48.checked 22300683420199 = true from checked_of_cells (cells := group3_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w314, none, some w5885, some w853, some w76, some w8715, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w5341, some w215, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w2490, some w8489, some w1901, some w15151,
  some w80, some w449, none, none, some w183, some w121, some w2489, some w7863, some w1871, some w3283, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w12968, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w2163, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24206, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10054
]
private def group3_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298091905825, 0, 434925763105, 508219136545, 591218950945, 653713111585,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23213998881, 27182791201, 31763700257, 35237820961,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23213998866, 27182860194, 31763696034,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 35184604756, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557891633, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2200598100, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446072
]⟩

private def group3_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22163248661031, group3_pathWords49, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group3_pathWords49.checked 22163248661031 = true from checked_of_cells (cells := group3_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w367, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w366, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w30753,
  some w633, some w5341, some w2514, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25895, some w26031, some w116, some w14, some w26779, some w10199, some w27605,
  some w80, some w29610, none, none, some w183, some w121, some w15, some w26778, some w10198, some w27604, some w85, some w29609,
  none, none, none, some w158, some w111, none, some w1158, none, some w10266, none, none, none,
  none, none, some w264, some w11326, some w2256, some w11398, some w13097, some w1036, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, some w6162, none, none, none, none, none, none, none, none, some w28306, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25400
]
private def group3_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 445225714465, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 445225714450, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 445100824660,
  508292636980, 589235385940, 654285873460, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11398383921, 15440706081, 18630611745, 23211909921, 27254231841, 32908854049, 35810612001,
  40926266145, 44935189281, 0, 0, 14049315234, 18630611730, 23211909906, 27254231826, 32908854034,
  35810611986, 40926266130, 44935189266, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 40892867091, 0, 0, 0, 0, 0, 23211909684,
  27254202676, 31768289844, 35810582836, 40892867124, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507090791, 0,
  0, 0, 0, 0, 0, 0, 0, 39479572056, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808449332
]⟩

private def group3_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22438151733799, group3_pathWords50, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords50.checked 22438151733799 = true from checked_of_cells (cells := group3_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w19404, some w13322, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  some w19403, some w1289, none, some w1879, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w3083,
  some w7489, some w1151, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w1156, some w11320, some w10174, some w7385,
  some w80, some w1275, none, none, some w183, none, some w1174, none, none, some w7384, some w85, some w1349,
  none, none, none, some w1463, some w10129, some w18260, some w1432, some w18681, some w10260, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w13001, some w1767, some w3683, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, some w2818, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10016, some w12621, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group3_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 370600813105, 435025322545, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 370600813075, 435025322515, 0,
  589574939155, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 589535815525, 654884025445, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 23211885345, 27189082657, 31764095537, 36951180065,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 23211885330, 0, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18916942355, 22708462099, 27003429395,
  31764095507, 36849558035, 39819125267, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36408734821, 40930251589, 43541694309, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925, 2558141253, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group3_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22164314022439, group3_pathWords51, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords51.checked 22164314022439 = true from checked_of_cells (cells := group3_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w5885, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, some w1289, none, some w1879, none, none, none, none, none, none, some w77, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, some w3083,
  none, some w1151, none, none, none, none, none, none, some w74, some w31488, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w4654, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w25894, some w26027, some w116, some w1156, some w11320, some w1901, some w1323,
  some w80, some w15432, none, none, some w183, some w121, some w1174, some w7863, none, some w1333, some w85, some w15431,
  none, none, none, some w158, some w10129, some w18283, some w1432, some w18679, some w10260, none, none, none,
  none, none, some w264, some w168, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w308, some w169, some w27848, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, some w6507, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5210, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group3_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 434925763105, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 435025322515, 0,
  589574939155, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 589535815525, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 582539777110, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696113190520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11398367537, 15373597217, 18630611745, 23211885345, 27189082657, 31763700257, 36344992545,
  40926266145, 44934927137, 0, 0, 14049315234, 18630611730, 23211885330, 27182860194, 0,
  36344992530, 40926266130, 44934927122, 0, 0, 0, 18630613539, 22708462099, 27189082659,
  31764095507, 36848433699, 39819125267, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36408736069, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507074407, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737048865, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group3_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22165387756071, group3_pathWords52, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords52.checked 22165387756071 = true from checked_of_cells (cells := group3_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells53 : List (Option (WordWitness 10)) := [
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
  none, some w149, none, none, some w12598, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1670, some w12669, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group3_pathWords53 : PathTable 10 := ⟨#[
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
  0, 2506597153, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350, 2739247222, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group3_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22441339404839, group3_pathWords53, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords53.checked 22441339404839 = true from checked_of_cells (cells := group3_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w6547, none, some w147, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w4149, some w12940, some w4596,
  some w79, some w41, none, none, some w17, some w4328, some w15, some w4571, none, some w4793, none, none,
  none, none, none, some w14930, some w111, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w12598, some w17863, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w25014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group3_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444685625905, 0, 591218950705, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27271865121, 32368765489, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 18681930259, 23211909651, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2506597153, 2810795041, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2722470006, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group3_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22441339404823, group3_pathWords54, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords54.checked 22441339404823 = true from checked_of_cells (cells := group3_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w3418, some w626, none, none, some w603, some w76, some w110, some w13, none, none,
  none, some w625, none, none, none, some w75, none, some w12, none, none, none, some w1145,
  none, none, none, none, none, none, none, none, none, none, some w1854, some w15568,
  none, some w15642, none, none, none, none, none, none, none, some w998, none, some w1118,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w14882, some w12788, some w3148, none, some w902, some w1707,
  some w80, some w141, none, none, some w11249, some w5799, some w3147, none, some w917, some w1706, some w85, some w142,
  none, none, none, some w12789, some w9222, none, none, none, none, none, none, none,
  none, none, some w12836, some w11341, some w7887, some w11435, some w15278, none, none, none, none, none,
  none, some w15057, some w1480, some w15213, some w11470, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w996,
  none, none, none, some w250, none, none, none, none, none, some w3129, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24418
]
private def group3_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224791132705, 298123240225, 0, 0, 517918177825, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298123240210, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298123239955, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371925328180, 453247112020,
  0, 590149194580, 0, 0, 0, 0, 0, 0, 0,
  453247112005, 0, 590149194565, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14337735201, 18632702497, 23245333281, 0, 32369885985, 36951184161,
  40926266145, 45507564321, 0, 0, 14049445794, 18632702514, 23245333266, 0, 32369885970,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18632702499, 23245333011, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23245333044,
  28327944500, 31837000532, 36884324660, 40393380692, 0, 0, 0, 0, 0,
  0, 28327944501, 31837000517, 36884324661, 40393380677, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164419873, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305270324
]⟩

private def group3_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22445634372391, group3_pathWords55, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords55.checked 22445634372391 = true from checked_of_cells (cells := group3_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w24, some w3418, some w626, some w11642, none, some w603, some w76, some w110, some w13, none, none,
  none, some w625, some w11641, none, none, some w75, none, some w12, none, none, none, some w1145,
  some w30330, none, none, none, none, none, none, none, none, none, some w1854, none,
  none, none, none, none, none, none, none, none, none, some w998, some w1405, some w1118,
  some w7489, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w25951, some w18133, some w3148, none, some w902, some w7385,
  some w80, some w1275, none, none, some w11249, some w18132, some w3147, none, some w917, some w7384, some w85, some w1349,
  none, none, none, some w26235, some w9222, none, none, none, none, none, none, none,
  none, none, some w12836, some w11341, none, some w11435, none, none, none, none, none, none,
  none, some w18383, some w1480, some w18701, some w11470, none, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, some w250, some w4122, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10016, some w24616, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group3_pathWords56 : PathTable 10 := ⟨#[
  0, 182946518065, 224791132705, 298123240225, 362547749665, 0, 517918177825, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298123240210, 362547749650, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298123239955, 362547749395, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371925328180, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247112005, 517981942885, 590149194565, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14069299745, 18950365985, 23245333281, 0, 32369885985, 36951180065,
  40926266145, 45507560225, 0, 0, 14049445794, 18950365970, 23245333266, 0, 32369885970,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18950365715, 23245333011, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23245333044,
  28327944500, 0, 36884324660, 0, 0, 0, 0, 0, 0,
  0, 28327945029, 31837000517, 36884325189, 40393380677, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  2271560481, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925, 2524586821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group3_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22445634380327, group3_pathWords56, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords56.checked 22445634380327 = true from checked_of_cells (cells := group3_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w626, none, none, none, none, none, none, none, none,
  some w26, some w625, none, some w9425, some w3191, some w1028, some w228, some w50, none, none, none, some w1145,
  none, some w11663, some w3190, some w1135, some w227, some w56, none, none, none, none, some w8011, none,
  none, some w8700, none, some w461, none, none, none, none, none, some w8025, none, some w8052,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w12788, some w3148, none, none, none,
  none, none, none, none, none, some w683, some w3147, some w18268, some w1846, some w1903, some w124, some w88,
  none, none, none, some w678, some w9222, some w12850, some w1817, some w1744, some w123, some w93, none, none,
  none, none, some w18215, some w12891, some w27474, some w13023, some w11460, some w1588, none, none, none, none,
  none, some w18382, some w1402, some w18700, some w13082, some w1203, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, none, none, none, none,
  none, some w12690, none, none, none, none, none, none, none, none, none, some w25106
]
private def group3_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298123240225, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298123240210, 0, 434892208690, 517918167970, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298123239955, 0, 434892208675, 517918167715,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371925332500, 0,
  0, 588732069460, 0, 700643309140, 0, 0, 0, 0, 0,
  453247181125, 0, 590149263685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18632702497, 23245333281, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23245333266, 27180763042, 32369885490,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23245333011, 27180763043,
  32369885475, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23245333012,
  28327948820, 32801658452, 36884328980, 38976255572, 43513312852, 0, 0, 0, 0,
  0, 28327944517, 31837069637, 36884324677, 40393449797, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 0,
  0, 0, 0, 0, 2808430883, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736887380
]⟩

private def group3_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22445902807567, group3_pathWords57, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords57.checked 22445902807567 = true from checked_of_cells (cells := group3_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w31579, some w1658, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w10224, some w28440, none, none, none, none, none,
  none, some w1870, some w169, some w11438, some w1767, none, none, none, none, none, none, none,
  some w1977, some w1674, some w15279, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12583, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group3_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 590459516500, 654884025940, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36408735316, 40703702612, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36903719749, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36408734806, 40703702102, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306482484, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group3_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454224310823, group3_pathWords58, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords58.checked 22454224310823 = true from checked_of_cells (cells := group3_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, none, some w76, some w110, some w13, none, none,
  none, some w2, some w136, none, none, some w75, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w31578,
  some w7489, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w2883, none, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w3825, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w11294, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w11438, some w1767, none, none, none, none, none, none, none,
  some w1847, some w28021, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10016, some w24636, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group3_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 590459516005, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22657213217, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22657213202, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22657212947, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36903719749, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36903719750, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925, 2543981381, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group3_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454224314919, group3_pathWords59, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group3_pathWords59.checked 22454224314919 = true from checked_of_cells (cells := group3_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1981, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w426, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w15004, none, some w837,
  some w418, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2295, some w181, some w2350, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w24621, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6413, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group3_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434910103345, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27181881137, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2536580182, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586072696,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group3_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454224437783, group3_pathWords60, 2, [0, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords60.checked 22454224437783 = true from checked_of_cells (cells := group3_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w183, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w1120, some w7321, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w11438, some w1767, none, none, none, none, none, none, none,
  some w1977, some w1674, some w15279, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group3_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22675038739, 27187061267,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36903719749, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36408734806, 40703702102, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group3_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454224568871, group3_pathWords61, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords61.checked 22454224568871 = true from checked_of_cells (cells := group3_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w9425, none, some w1028, some w228, some w50, none, none, none, some w25,
  none, some w11663, none, some w1135, some w227, some w56, none, none, none, none, some w27, none,
  none, some w8700, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w8703, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, some w377, none, none, none, some w1903, none, some w88,
  none, none, none, some w1269, none, none, none, some w1744, none, some w93, none, none,
  none, none, none, none, none, some w11429, none, some w1588, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, some w3129, none, none,
  none, some w2587, none, some w2436, none, none, none, some w7249, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, some w24431, none, some w14740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group3_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434892208690, 0, 591218950450,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434892208675, 0,
  591218950435, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588732069460, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 590460621910, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 0, 0, 0,
  36951184402, 0, 45507564562, 0, 0, 0, 18630681107, 0, 0,
  0, 36951184403, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 36795217492, 0, 43513312852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 1164419858, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 1164419603, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 2306486804, 0, 2719577684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group3_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22454492742159, group3_pathWords62, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords62.checked 22454492742159 = true from checked_of_cells (cells := group3_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w5885, none, some w76, some w110, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, some w116, none, none, none, some w914,
  none, some w982, none, none, none, some w121, none, none, none, some w988, none, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7371, none, some w1036, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, some w4747,
  none, none, none, some w250, none, some w2663, none, none, none, some w11055, none, none,
  none, some w1021, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12583, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group3_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434925763105, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 18630611745, 0, 0, 0, 36899734305,
  0, 45489668897, 0, 0, 0, 18630611730, 0, 0, 0,
  36899734290, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36828771924, 0, 43546867284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 1164415777, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 1164415762, 0, 0,
  0, 2271560466, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306482484, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group3_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22455298048551, group3_pathWords63, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group3_pathWords63.checked 22455298048551 = true from checked_of_cells (cells := group3_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch83 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group3_seed0, group3_seed1, group3_seed2, group3_seed3, group3_seed4, group3_seed5, group3_seed6, group3_seed7, group3_seed8, group3_seed9, group3_seed10, group3_seed11, group3_seed12, group3_seed13, group3_seed14, group3_seed15, group3_seed16, group3_seed17, group3_seed18, group3_seed19, group3_seed20, group3_seed21, group3_seed22, group3_seed23, group3_seed24, group3_seed25, group3_seed26, group3_seed27, group3_seed28, group3_seed29, group3_seed30, group3_seed31, group3_seed32, group3_seed33, group3_seed34, group3_seed35, group3_seed36, group3_seed37, group3_seed38, group3_seed39, group3_seed40, group3_seed41, group3_seed42, group3_seed43, group3_seed44, group3_seed45, group3_seed46, group3_seed47, group3_seed48, group3_seed49, group3_seed50, group3_seed51, group3_seed52, group3_seed53, group3_seed54, group3_seed55, group3_seed56, group3_seed57, group3_seed58, group3_seed59, group3_seed60, group3_seed61, group3_seed62, group3_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group4_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w13322, none, some w76, none, some w13, none, none,
  none, none, none, none, none, some w75, none, some w12, none, none, none, some w25,
  none, some w1289, none, some w1879, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w3083,
  none, some w1151, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w1156, some w11320, some w10174, some w914,
  some w80, some w982, none, none, some w183, none, some w1174, none, none, some w988, some w85, some w1015,
  none, none, none, some w1269, some w10129, some w26737, some w1432, some w18679, some w10260, none, none, none,
  none, none, some w1617, some w168, none, none, none, none, none, none, none, none,
  none, some w1870, some w169, some w11438, some w1767, some w3683, none, none, none, none, none, none,
  some w1977, some w1674, some w15279, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17217, none,
  none, some w5210, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8390, none, some w24502,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group4_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 435025322545, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 435025322515, 0,
  589574939155, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 589535815525, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23211885345, 27189082657, 31764095537, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23211885330, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 22708462099, 27189027347,
  31764095507, 36848433699, 39819125267, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36903719749, 40930251589, 43541694309, 0, 0, 0,
  0, 0, 0, 32650638422, 36408734806, 40703702102, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 878082593, 0, 0, 1737048865, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699324435, 0, 2309449027, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group4_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22181493883431, group4_pathWords0, 3, [0, 2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords0.checked 22181493883431 = true from checked_of_cells (cells := group4_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w147, some w152, some w11, none, none,
  some w26, some w1234, some w769, some w1261, none, some w1028, some w151, some w50, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, some w7479, none, some w397, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w3524, some w14, some w1764, some w1976, some w1707,
  some w10280, some w141, none, none, some w17, some w2249, some w15, some w2076, some w1975, some w1706, some w10279, some w142,
  none, none, none, none, some w1598, some w554, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w7876, some w2445, none, some w10278, none, none, none, none, none, none, none,
  some w7895, some w9297, some w28622, none, none, none, none, none, none, none, none, some w8556,
  some w2345, none, none, none, none, none, none, none, none, none, some w8588, some w2347,
  none, none, none, none, none, none, none, none, none, some w8611, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12531,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group4_pathWords1 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 251665994770, 320385471250, 371390562610, 444690879250, 0, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091953, 23211909921, 27793179185, 32374018849, 36951184161,
  40930399009, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793178930, 32374018834,
  36951184146, 40930398994, 45507564306, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793178933, 32374006069, 0, 40930386229, 0, 0, 0, 0,
  0, 0, 0, 32374002518, 36410889046, 40930382678, 0, 0, 0,
  0, 0, 0, 0, 0, 36947703143, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407436408, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043691913, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1738822418,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group4_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361298207, group4_pathWords1, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords1.checked 22849361298207 = true from checked_of_cells (cells := group4_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w592, some w1262, none, some w76, some w152, some w13, none, none,
  none, some w1234, some w591, some w1261, none, some w75, some w151, some w12, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1142, some w1976, some w1707,
  some w80, some w141, none, none, some w17, some w2249, some w15, some w1128, some w1975, some w1706, some w85, some w142,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, none, some w10278, none, none, none, none, none, none, none,
  some w3533, some w9297, some w11494, none, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24863
]
private def group4_pathWords2 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390563105, 444690879265, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 320385471250, 371390563090, 444690879250, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793179425, 32374018849, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793179410, 32374018834,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 0, 40930386229, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36410889046, 40930386774, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588104312
]⟩

private def group4_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361298231, group4_pathWords2, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords2.checked 22849361298231 = true from checked_of_cells (cells := group4_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w147, some w152, some w11, none, none,
  some w26, some w2, some w136, none, none, some w1028, some w151, some w50, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w13411, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, none, some w290,
  some w4605, some w41, none, none, some w1478, some w359, some w15, some w2076, none, some w292, some w4604, some w88,
  none, none, none, none, some w1598, some w554, none, some w5561, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w18646, some w1726, none, none, none, none, none, none, none,
  some w1420, some w1551, some w18909, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, none, none, some w7792, some w193, none, none, none, none, none, none, none,
  none, some w11121, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14707
]
private def group4_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654885131365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 0, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793178930, 0,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36409840741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36409840726, 40930320710, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 0, 0,
  2271519521, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 2271519506, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920568
]⟩

private def group4_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361306143, group4_pathWords3, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords3.checked 22849361306143 = true from checked_of_cells (cells := group4_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, some w76, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w75, some w151, some w12, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w2840, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1142, none, some w7385,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w1128, none, some w7384, some w85, some w1349,
  none, none, none, none, some w1024, some w554, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w11424, some w583, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, none, none, some w250, some w4122, none, none, none, none, none, none, none,
  none, some w1021, some w8432, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group4_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179425, 0, 36951180065,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27793179410, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409779301, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 0, 0,
  2271560481, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557887250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group4_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361306167, group4_pathWords4, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords4.checked 22849361306167 = true from checked_of_cells (cells := group4_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1488, some w13272, some w1235, some w415, some w1262, none, some w7476, none, some w11, none, none,
  none, some w1234, none, some w1261, none, some w7475, none, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, none, none,
  none, some w630, none, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, some w5624, some w9479, some w700,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w12826, some w1764, some w1976, some w7931,
  some w10280, some w1335, none, none, some w12766, some w2249, none, some w4998, some w1975, some w7930, some w10279, some w1348,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, none, none, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w7929, some w10278, some w1675, none, none, none, none, none, none,
  some w3533, some w9297, some w1708, some w2551, none, none, none, none, none, none, none, some w4167,
  some w2345, none, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23916, none, some w24331, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group4_pathWords5 : PathTable 10 := ⟨#[
  0, 157463045425, 229370340385, 320385471265, 371390562865, 444690879265, 0, 591169737505, 0,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 591169737490,
  0, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 0, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 591216644950, 654886179670, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211910177, 27793179185, 32374018849, 36951053089,
  40930399009, 45507433249, 0, 0, 14335646274, 20024091954, 0, 27793179954, 32374018834,
  36951053074, 40930398994, 45507433234, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 36951040309, 40930386229, 45507420469, 0, 0, 0,
  0, 0, 0, 32374006614, 36410889046, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408484984, 44058236536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44060469129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1738822433, 0,
  2275693345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group4_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22574483653399, group4_pathWords5, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords5.checked 22574483653399 = true from checked_of_cells (cells := group4_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w147, some w152, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w2840, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w202, some w2387, none, none,
  some w4605, none, none, none, none, none, some w203, some w2386, none, none, some w4604, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, none, some w583, none, none, none, none, none, none, none,
  none, none, some w4175, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  some w5207, some w4537, none, none, some w7805, none, none, none, none, none, some w5484, some w17358,
  none, none, some w10036, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, none, some w4547, none, none, none,
  none, none, none, none, none, none, some w14701
]
private def group4_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22675039009, 26970006305, 0, 0,
  40926225185, 0, 0, 0, 0, 0, 22675038994, 26970006290, 0,
  0, 40926225170, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 1450484513, 1699193633, 0,
  0, 2557780769, 0, 0, 0, 0, 0, 1450484498, 1699193618,
  0, 0, 2557780754, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 0, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558145094
]⟩

private def group4_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361568279, group4_pathWords6, 2, [0, 1, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords6.checked 22849361568279 = true from checked_of_cells (cells := group4_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w753, some w10373, some w314, some w415, none, some w2180, some w147, some w2228, some w11, none, none,
  some w30160, some w313, some w769, none, some w2179, some w1028, some w2227, some w50, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w6539, none,
  none, none, none, none, none, none, none, none, none, some w6548, none, none,
  some w2366, none, none, none, none, none, none, none, some w6557, none, some w6577, none,
  none, none, none, none, none, none, none, none, none, some w408, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26025, some w6095, some w2490, some w15012, some w7883, some w837,
  some w79, some w3296, none, none, some w11255, some w3143, some w2489, some w15011, some w5542, some w1903, some w124, some w3295,
  none, none, none, none, some w1598, some w554, none, some w1744, some w16, some w93, none, none,
  none, none, some w12832, some w12886, none, none, none, none, none, none, none, none,
  none, some w15050, some w12962, some w27544, some w13157, some w4826, none, none, none, none, none, none,
  some w15144, none, some w15358, some w13209, none, none, none, none, none, none, none, none,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w15356, some w2680,
  none, none, none, none, none, none, none, none, none, some w15428, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23694, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24924
]
private def group4_pathWords7 : PathTable 10 := ⟨#[
  0, 156069697585, 243109614625, 298091905825, 371390562865, 0, 508226536225, 591218950705, 662589375265,
  728121033265, 0, 0, 243109614610, 298091905810, 371390562610, 0, 508226536210, 591218950450,
  662589375250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423982100, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225574725, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 526539428950, 0, 663441511510, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15194350913, 18630744113, 23213998881, 27190068001, 31764158513, 36951184417,
  40926265905, 44114084641, 0, 0, 15194350914, 18630744114, 23213998866, 27190067986, 31764158514,
  36951184402, 40926265650, 44114084626, 0, 0, 0, 0, 23211910163, 27793179155,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23213998868,
  27826598420, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598213, 32908714309, 35199952741, 41465094469, 44058249061, 0, 0, 0,
  0, 0, 0, 32908710998, 0, 41465091158, 44966220886, 0, 0,
  0, 0, 0, 0, 0, 0, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136568, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894473, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1420264210, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2591568197
]⟩

private def group4_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22574491779615, group4_pathWords7, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords7.checked 22574491779615 = true from checked_of_cells (cells := group4_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w753, some w10373, some w314, some w592, none, some w2180, some w76, some w2228, some w13, none, none,
  none, some w313, some w591, none, some w2179, some w75, some w2227, some w12, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, none, none, none, none, none, none, none, none, some w175, none, none,
  some w2366, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, none, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w2490, some w1142, some w7883, some w837,
  some w80, some w3296, none, none, some w11255, some w3143, some w2489, some w1128, some w5542, some w3283, some w85, some w3295,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, none, none, none, none, none, none, none,
  none, some w3397, some w2891, some w15147, some w2898, some w4826, none, none, none, none, none, none,
  some w3837, none, some w4617, some w2991, none, none, none, none, none, none, none, none,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23740, none,
  none, none, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12635
]
private def group4_pathWords8 : PathTable 10 := ⟨#[
  0, 156069697585, 243109614625, 298091905825, 371390563105, 0, 508226536225, 591218950945, 662589375265,
  728121033505, 0, 0, 0, 298091905810, 371390563090, 0, 508226536210, 591218950930,
  662589375250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 23213998881, 27793179425, 31764158513, 36951184417,
  40926266145, 44114084641, 0, 0, 15194350914, 18630744114, 23213998866, 27793179410, 31764158514,
  36951184434, 40926266130, 44114084626, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 35184224101, 41465090629, 44058249061, 0, 0, 0,
  0, 0, 0, 32908715094, 0, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450853138, 0,
  0, 0, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2591568453
]⟩

private def group4_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22574491779639, group4_pathWords8, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords8.checked 22574491779639 = true from checked_of_cells (cells := group4_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1488, some w10373, some w1235, some w415, some w1262, some w2180, some w147, some w2228, some w11, none, none,
  none, some w1234, none, some w1261, some w2179, none, some w2227, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w630, none, some w67, none, none, none, none, none, some w1471, none, none,
  some w2366, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w2490, some w15012, some w1976, some w1707,
  some w10280, some w141, none, none, some w11255, some w2249, some w2489, some w15011, some w1975, some w1706, some w10279, some w142,
  none, none, none, none, some w1024, some w554, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3529, some w2445, some w15147, some w10278, some w4826, none, none, none, none, none, none,
  some w3533, some w9297, some w11494, some w2991, none, none, none, none, none, none, none, some w4167,
  some w2345, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23914, none, none, some w24739, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group4_pathWords9 : PathTable 10 := ⟨#[
  0, 157463045425, 243109614625, 320385471265, 371390562865, 444690879265, 508226536225, 591218950705, 662589375265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23213998881, 27190068001, 32374018849, 36951184161,
  40930399009, 45507564321, 0, 0, 15194350914, 20024091954, 23213998866, 27190067986, 32374018834,
  36951184146, 40930398994, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793179189, 32374006069, 35184224101, 40930386229, 44058249061, 0, 0, 0,
  0, 0, 0, 32374006614, 36410889046, 40930386774, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738809653, 0, 0, 2558149173, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2588021590
]⟩

private def group4_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22574491779863, group4_pathWords9, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords9.checked 22574491779863 = true from checked_of_cells (cells := group4_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells10 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w12561, some w7803, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811
]
private def group4_pathWords10 : PathTable 10 := ⟨#[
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
  2238161697, 2555683617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832
]⟩

private def group4_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849394852375, group4_pathWords10, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords10.checked 22849394852375 = true from checked_of_cells (cells := group4_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w1235, none, some w1262, none, some w2559, some w152, some w5094, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  none, some w10394, none, some w1956, none, some w5093, none, none, none, none, some w5320, some w30536,
  none, some w1857, none, some w135, none, none, none, none, none, some w5325, none, none,
  none, none, none, none, none, none, none, none, some w5332, some w31502, none, some w8749,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25875, some w25964, some w14909, some w14, some w18265, some w1976, some w1707,
  some w10280, some w141, none, none, some w5796, some w2249, some w15, some w4998, some w1975, some w1706, some w10279, some w142,
  none, none, none, some w134, some w14967, some w26751, some w2808, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9235, some w12907, some w27862, some w4362, some w29629, none, none, none, none,
  none, some w6113, some w5818, some w6133, none, some w588, none, none, none, none, none, none,
  some w6469, some w15201, some w28260, some w15433, none, none, none, none, none, none, none, some w6134,
  some w5278, some w13197, none, none, none, none, none, none, none, none, some w6142, some w1485,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23894, none, none, none, some w25412,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25413
]
private def group4_pathWords11 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 320385471265, 0, 444690879265, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 0, 435041112595, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 434616502180,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 588967660150, 0, 705768364150, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11148084529, 14305167649, 18583357729, 23211909921, 27173292321, 32374018849, 36951184161,
  40930399009, 45507564321, 0, 0, 15642032274, 20024091954, 23211909906, 27793179954, 32374018834,
  36951184146, 40930398994, 45507564306, 0, 0, 0, 18630611475, 22724252179, 27190069539,
  31764156947, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642900, 31762491812, 36416131924, 39212185172, 44972512084, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36810499941, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365585494, 36416131926, 39211846262, 44972512086, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 44110522759, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737040724, 0, 0, 0, 2810782548, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810782550
]⟩

private def group4_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849898169095, group4_pathWords11, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords11.checked 22849898169095 = true from checked_of_cells (cells := group4_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, none, some w84, none, some w2559, some w152, some w5094, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  none, some w10394, none, some w1956, none, some w5093, none, none, none, none, some w5320, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w5325, none, some w11710,
  none, none, none, none, none, none, none, none, some w5332, some w10430, none, some w1254,
  none, none, none, none, none, none, none, some w5340, none, none, none, none,
  none, none, none, none, none, none, some w5625, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w15013, some w6464, some w290,
  some w2985, some w7980, none, none, some w5796, some w51, some w203, some w692, none, some w292, some w1201, none,
  none, none, none, some w134, some w14967, some w1311, some w2808, some w4791, none, some w7981, none, none,
  none, none, some w6102, some w9236, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w6113, some w5818, some w15207, some w13068, some w2217, none, none, none, none, none, none,
  some w6469, some w27903, some w28272, some w2082, none, none, none, none, none, none, none, some w6134,
  some w5278, none, none, none, none, none, none, none, none, none, some w6142, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w14631, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14645
]
private def group4_pathWords12 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 0, 434991899425, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 0, 435041112595, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390026660, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444682287685, 0, 588967987045, 0, 0, 0, 0, 0, 0,
  0, 0, 517846836310, 588967998550, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 588967986535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 627394762360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27190069537, 31764156977, 36344996641,
  40926267953, 44114086177, 0, 0, 15642032274, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 22724252179, 27186991635,
  31764156947, 36344998179, 0, 44114086179, 0, 0, 0, 0, 23211877284,
  27792642980, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27792652869, 32365427269, 36810499909, 39212173157, 43774478149, 0, 0, 0,
  0, 0, 0, 32365585494, 36813042774, 39212184662, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36813030759, 39212172647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39252678264, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2269811249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300814422
]⟩

private def group4_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849898430983, group4_pathWords12, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords12.checked 22849898430983 = true from checked_of_cells (cells := group4_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w15508, some w10373, some w314, some w415, some w13323, some w2180, some w147, some w2228, some w11, none, none,
  none, some w313, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, some w10394, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w31249, none, some w907, none, none, none, none, none, some w175, none, none,
  some w2366, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w31248, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w13467, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2490, some w15012, some w6464, some w837,
  some w79, some w3296, none, none, some w11255, some w3143, some w2489, some w15011, some w5542, none, some w5037, some w3295,
  none, none, none, some w134, some w14967, some w554, some w2808, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w27548, some w1849, some w2900, none, none, none, none,
  none, some w3397, some w2891, some w15147, some w2898, some w4826, none, none, none, none, none, none,
  some w3837, some w27540, some w4617, some w2991, none, none, none, none, none, none, none, some w27547,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w19139, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, some w12635, none, none, none,
  none, none, none, none, none, none, some w1386
]
private def group4_pathWords13 : PathTable 10 := ⟨#[
  0, 178850789425, 243109614625, 298091905825, 371390562865, 435041112625, 508226536225, 591218950705, 662589375265,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 435041112595, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 562952828500, 0, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 562952815975, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 705825354025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23213998881, 27190068001, 31764156977, 36951184417,
  40926265905, 44114084641, 0, 0, 15194350914, 18630744114, 23213998866, 27190067986, 31764158514,
  0, 41411835954, 44114084626, 0, 0, 0, 18630611475, 22724252179, 27793179155,
  31764156947, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 35208722004, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 35184224101, 41465090629, 44058249061, 0, 0, 0,
  0, 0, 0, 32908715094, 35184550998, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 35208709479, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44114084649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 2591568453, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398
]⟩

private def group4_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22575028650519, group4_pathWords13, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords13.checked 22575028650519 = true from checked_of_cells (cells := group4_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells14 : List (Option (WordWitness 10)) := [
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
  some w3645, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group4_pathWords14 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group4_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22851508781591, group4_pathWords14, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords14.checked 22851508781591 = true from checked_of_cells (cells := group4_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w19432, none, some w2089, some w76, some w152, some w13, none, none,
  none, some w625, some w19431, none, some w2088, some w75, some w151, some w12, none, none, none, none,
  some w13306, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12790, some w3148, some w18386, some w902, some w18703,
  some w80, some w41, none, none, some w17, some w5799, some w3147, some w18385, some w917, some w18702, some w85, some w204,
  none, none, none, none, some w18217, some w15060, some w297, some w15215, some w16, some w92, none, none,
  none, none, some w6452, some w4338, none, some w4597, none, none, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w17631, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords15 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 371925336865, 0, 517918204705, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298123240210, 371925336850, 0, 517918204690, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 0, 371925336595, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632702513, 23245333281, 28327953185, 32369885985, 36884333345,
  40926266145, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 28327953170, 32369885970,
  36884333330, 40926266130, 45507564594, 0, 0, 0, 0, 23245333539, 28327952915,
  32369885715, 36884333075, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 0, 36884328740, 0, 0, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2524594962, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22857951232567, group4_pathWords15, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords15.checked 22857951232567 = true from checked_of_cells (cells := group4_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w15541, some w30786, some w2089, some w31559, some w152, some w11, none, none,
  none, some w1234, none, some w30785, some w2088, some w31558, some w151, none, none, none, none, none,
  some w13306, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w630, none, some w67, none, none, none, none, none, some w30784, none, some w31557,
  none, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, some w13466, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w3148, some w26999, some w12923, some w1707,
  some w28420, some w141, none, none, some w17, some w2249, some w3147, some w27001, some w12922, some w1706, some w28419, some w142,
  none, none, none, none, some w18217, some w15060, some w297, some w15215, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w1792, some w4597, some w162, some w365, none, none, none, none,
  none, some w27000, some w12921, some w28003, some w28418, none, none, none, none, none, none, none,
  some w3533, some w9297, some w11494, none, none, none, none, none, none, none, none, some w4167,
  some w2345, some w19128, none, none, none, none, none, none, none, none, some w4376, some w2347,
  none, none, none, none, none, none, none, none, none, some w4621, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12531,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6415
]
private def group4_pathWords16 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371925336625, 453247259425, 517918204705, 590149341985, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 453247259410, 517918204690, 590149341970,
  654820287250, 0, 0, 0, 0, 0, 371925336595, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  453247246645, 0, 590149329205, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 704931785095, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23245333281, 28327952945, 31837147937, 36951184161,
  40393528097, 45507564321, 0, 0, 15729124674, 20024091954, 23245333266, 28327953714, 31837147922,
  36951184146, 40393528082, 45507564306, 0, 0, 0, 0, 23245333539, 28327952915,
  32369885715, 36884333075, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32369881380, 36884328740, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327952949, 31837135157, 36884333109, 40393515317, 0, 0, 0, 0,
  0, 0, 0, 32374006614, 36410889046, 40930386774, 0, 0, 0,
  0, 0, 0, 0, 0, 36947768679, 41408345447, 44060469639, 0,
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

private def group4_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22857951232791, group4_pathWords16, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords16.checked 22857951232791 = true from checked_of_cells (cells := group4_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w626, some w15541, some w13323, some w2089, some w147, some w152, some w11, none, none,
  none, some w625, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w13306, some w10394, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w3148, some w15013, some w1297, some w290,
  some w79, some w41, none, none, some w17, some w5799, some w3147, none, some w10188, some w292, some w1201, none,
  none, none, none, some w134, some w26426, some w15060, some w297, some w15215, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w15141, some w4597, some w4362, some w474, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w11131, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group4_pathWords17 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298123240225, 371925336625, 435041112625, 517918204705, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371925336595, 435041112595, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23245333281, 27190069537, 32369885745, 36344996641,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 0, 32369887794,
  36344996626, 40926267954, 0, 0, 0, 0, 18630611475, 22724121107, 28327952915,
  32369885715, 36884333075, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32800675412, 36884328740, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2305270564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group4_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22858488103447, group4_pathWords17, 3, [3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords17.checked 22858488103447 = true from checked_of_cells (cells := group4_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, none, none, some w76, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w75, some w151, some w12, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, none, none, some w250, some w2327, some w2663, none, none, none, none, none, none,
  none, some w1021, some w6067, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group4_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 0, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group4_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22866541167159, group4_pathWords18, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords18.checked 22866541167159 = true from checked_of_cells (cells := group4_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w2093, some w152, some w11, none, none,
  none, some w2, some w136, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w13381,
  some w2840, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w2883, none, none, some w290,
  some w3674, none, none, none, none, none, some w3825, none, none, some w292, some w3673, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4598, some w583, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  some w5767, none, none, some w7792, some w14680, none, none, none, none, none, some w9101, none,
  none, some w11121, some w17633, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w12601, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group4_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 590460560485, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 22657213217, 0, 0, 36344996641,
  40639963937, 0, 0, 0, 0, 0, 22657213202, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 1416078113, 0, 0,
  2271519521, 2539954977, 0, 0, 0, 0, 0, 1416078098, 0,
  0, 2271519506, 2539954962, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2544046661, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group4_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22866541175319, group4_pathWords19, 2, [0, 1, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords19.checked 22866541175319 = true from checked_of_cells (cells := group4_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, some w13323, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, some w10394, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14872, some w488, some w369, some w14, some w15013, some w6464, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, some w134, some w6103, some w554, some w2808, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, some w588, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords20 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 435041112625, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 435041112595, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11129932337, 15728006177, 18630681377, 23211909921, 27190069537, 31764156977, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 18630611475, 23212999187, 27793179155,
  31764156947, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22867078038039, group4_pathWords20, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords20.checked 22867078038039 = true from checked_of_cells (cells := group4_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w6200, some w1028, some w151, some w50, none, none, none, none,
  some w1010, none, some w5893, some w1135, some w31969, some w56, none, none, none, none, some w27, none,
  some w401, none, some w6213, none, none, none, none, none, none, some w31, none, none,
  some w7485, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, none, some w7853, some w15, some w2076, some w6472, some w292, some w28623, some w88,
  none, none, none, some w6891, some w1598, some w2288, some w6127, some w1744, some w28624, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w13003, some w18908, none, none, none, none, none,
  none, some w239, some w86, some w9285, some w1726, none, none, none, none, none, none, none,
  some w232, some w1551, some w4606, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24332,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group4_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517984313650, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517984313635,
  591218950435, 654886396195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654885131860, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654815935045, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 0, 20024090930, 23211909906, 27793178930, 32374019602,
  36344996626, 40930399762, 45507564562, 0, 0, 0, 20024090915, 23211910163, 27793178915,
  32374019603, 36951184403, 40930399763, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36409841236, 40930317908, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36340644421, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40930317398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2275694099, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group4_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22849361298959, group4_pathWords21, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group4_pathWords21.checked 22849361298959 = true from checked_of_cells (cells := group4_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w2361, some w76, some w31972, some w13, none, none,
  none, none, some w591, none, some w2360, some w75, some w31971, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w265, none, some w1658, none, none, none, none, none, none, some w66, none, none,
  some w4860, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2881, some w1282, some w1142, some w6923, some w27860,
  some w80, some w449, none, none, some w183, some w2880, some w5525, some w1128, some w4585, some w27859, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w1374, some w10224, some w11489, none, none, none, none, none,
  none, some w308, some w169, some w7904, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group4_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517984314145, 591218950945, 654886396705,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517984314130, 591218950930,
  654886396690, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 654884025940, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654817962565, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091425, 23211909681, 27793179425, 32374019633, 36411106081,
  40926266145, 45507564593, 0, 0, 14049315234, 20024091410, 23211910194, 27793179410, 32374019634,
  36411106066, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36408735316, 40930260564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36342671941, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group4_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22711922348583, group4_pathWords22, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group4_pathWords22.checked 22711922348583 = true from checked_of_cells (cells := group4_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, some w76, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w75, some w151, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w7489, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, some w1142, none, some w7385,
  some w80, some w1275, none, none, some w183, some w359, some w15, some w1128, none, some w7384, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w13001, some w1767, none, none, none, none, none, none, none,
  some w1847, some w1674, some w7946, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w4122, none, none, none, none, none, none, none,
  none, some w1021, some w8432, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7278
]
private def group4_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654884025445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 27793179425, 0, 36951180065,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 27793179410, 0,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36408734821, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36408734806, 40930251590, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2557887265, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2557887250, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586003064
]⟩

private def group4_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22986800259623, group4_pathWords23, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords23.checked 22986800259623 = true from checked_of_cells (cells := group4_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w5063, none, some w76, some w2615, some w13, none, none,
  none, none, some w591, some w5062, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w6454, some w1142, none, some w6486,
  some w80, some w973, none, none, some w183, none, some w6453, some w1128, none, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w957, some w9343, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23842, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8435
]
private def group4_pathWords24 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435815072545, 0, 591218950945, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 435815072530, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23498212129, 27793179425, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 23498212114, 27793179410, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36344996371, 40925176339, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702511393, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586002808
]⟩

private def group4_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22711922868775, group4_pathWords24, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords24.checked 22711922868775 = true from checked_of_cells (cells := group4_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w367, some w4848, some w76, some w31876, some w13, none, none,
  none, none, some w591, some w366, some w4847, some w75, some w31875, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w633, none, some w2514, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w26777, some w10199, some w27603,
  some w80, some w449, none, none, some w183, none, some w5525, some w26776, some w10198, some w27602, some w85, some w204,
  none, none, none, some w158, some w111, some w5810, some w1158, some w957, some w10266, none, none, none,
  none, none, some w264, some w11326, some w2256, some w11398, some w13097, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w1793, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w24740, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7806
]
private def group4_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 445225714465, 508292645665, 591218950945, 654285882145,
  728121033505, 0, 0, 0, 0, 371390563090, 445225714450, 508292645650, 591218950930,
  654285882130, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  508292636980, 0, 654285873460, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27254211361, 32908854049, 35810591521,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23211910194, 27254211346, 32908854034,
  35810591506, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27788616211,
  31768289811, 36344996371, 40892867091, 0, 0, 0, 0, 0, 23211909684,
  27254202676, 31768289844, 35810582836, 40892867124, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2558149409, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867352
]⟩

private def group4_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22711955898919, group4_pathWords25, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords25.checked 22711955898919 = true from checked_of_cells (cells := group4_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w30588, none, some w1028, some w151, some w50, none, none, none, some w25,
  some w1010, some w30587, none, some w1135, some w541, some w56, none, none, none, none, some w27, none,
  none, some w8700, none, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w26749, some w10176, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w26750, some w10175, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, none, some w11429, some w11460, some w1588, none, none, none, none,
  none, some w675, some w86, some w18656, some w1726, some w1203, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group4_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435041112370, 0, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 435041112355, 0,
  591218950435, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588732069460, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27190069522, 31764156722,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27190069523,
  31764156707, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36795217492, 38976255572, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36795754341, 40930320709, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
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

private def group4_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22987068686863, group4_pathWords26, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords26.checked 22987068686863 = true from checked_of_cells (cells := group4_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, some w30590, none, some w76, some w152, some w13, none, none,
  none, some w2, some w591, some w30589, none, some w75, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w5341, none, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w26428, some w1142, some w3833, some w290,
  some w80, some w449, none, none, some w6090, some w121, some w26427, some w1128, some w3661, some w292, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w7371, some w10258, some w1036, none, none, none, none,
  none, some w308, some w169, some w9304, some w1767, some w1110, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 435041112865, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 435041112850, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 589235385940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22724252449, 27793179425, 31764157217, 36344996641,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 22724252434, 27793179410, 31764157202,
  36344996626, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36828771924, 39479572052, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36827211621, 40930251589, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22987873993255, group4_pathWords27, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords27.checked 22987873993255 = true from checked_of_cells (cells := group4_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, some w13322, none, some w76, some w2615, some w13, none, none,
  none, none, some w591, none, none, some w75, none, some w12, none, none, none, some w25,
  some w4019, some w1289, none, some w1879, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w3083,
  none, some w1151, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1156, some w1142, some w10174, some w18678,
  some w80, some w449, none, none, some w183, none, some w1174, some w1128, none, some w3283, some w85, some w204,
  none, none, none, some w158, some w10129, some w7330, some w1432, some w957, some w10260, none, none, none,
  none, none, some w264, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w27945, some w1767, some w3683, none, none, none, none, none, none,
  some w336, some w1674, some w2505, some w2818, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17323, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10016
]
private def group4_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 435025322545, 0, 591218950945, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 371390194195, 435025322515, 0,
  589574939155, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 589535815525, 0, 696108287845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211885345, 27793179425, 31764095537, 36848433697,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23211885330, 27793179410, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22708462099, 27792810515,
  31764095507, 36344996371, 39819125267, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36846085989, 40930251589, 43541694309, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 43506767990, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450853153, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275545925
]⟩

private def group4_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22714069828135, group4_pathWords28, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords28.checked 22714069828135 = true from checked_of_cells (cells := group4_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w626, none, none, some w2089, none, some w152, none, none, none,
  some w26, some w625, some w30453, none, some w2088, some w1028, some w151, some w50, none, none, none, some w1145,
  some w30452, none, some w4641, some w1135, some w541, some w56, none, none, none, none, some w8011, none,
  none, none, none, none, none, none, none, none, none, some w8025, none, some w8052,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w12788, some w3148, none, some w15118, some w290,
  some w3850, none, none, none, none, some w5799, some w3147, some w26998, some w1846, some w292, some w124, some w88,
  none, none, none, some w12789, some w9222, some w26997, some w1817, some w957, some w123, some w93, none, none,
  none, none, some w18215, some w12891, none, some w13023, none, none, none, none, none, none,
  none, some w18382, some w1402, some w18700, some w13082, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23738, none, none, some w24417,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9133
]
private def group4_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298123240225, 0, 0, 517918204705, 0, 654820287265,
  0, 0, 0, 251665994770, 298123240210, 371925336370, 0, 517918204690, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 298123239955, 371925336355, 0, 517918204435,
  591218950435, 654820286995, 728121032995, 0, 0, 0, 0, 371925332500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247181125, 0, 590149263685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18632702497, 23245333281, 0, 32369887777, 36344996641,
  40926267937, 0, 0, 0, 0, 18632702514, 23245333266, 28327952690, 32369885490,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18632702499, 23245333011, 28327952675,
  32369885475, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23245333012,
  28327948820, 0, 36884328980, 0, 0, 0, 0, 0, 0,
  0, 28327944517, 31837069637, 36884324677, 40393449797, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450852643,
  0, 0, 2305270291, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615045
]⟩

private def group4_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22995390185999, group4_pathWords29, 3, [2, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords29.checked 22995390185999 = true from checked_of_cells (cells := group4_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w3418, some w626, some w19432, none, some w2089, some w76, some w152, some w13, none, none,
  none, some w625, some w19431, none, some w2088, some w75, some w151, some w12, none, none, none, some w1145,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w1854, none,
  none, none, none, none, none, none, none, none, none, some w998, none, some w1118,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12788, some w3148, some w18386, some w902, some w18703,
  some w80, some w449, none, none, some w11249, some w5799, some w3147, some w18385, some w917, some w18702, some w85, some w204,
  none, none, none, some w12789, some w9222, none, some w11378, some w957, some w2079, none, none, none,
  none, none, some w12836, some w11341, none, some w11435, none, none, none, none, none, none,
  none, some w18383, some w1480, some w18701, some w11470, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w17631, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224791132705, 298123240225, 371925336865, 0, 517918204705, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298123240210, 371925336850, 0, 517918204690, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 298123239955, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371925328180, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247112005, 0, 590149194565, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632702497, 23245333281, 28327953185, 32369885985, 36884333345,
  40926266145, 45507564593, 0, 0, 14049445794, 18632702514, 23245333266, 28327953170, 32369885970,
  36884333330, 40926266130, 45507564594, 0, 0, 0, 18632702499, 23245333011, 0,
  32369887779, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23245333044,
  28327944500, 0, 36884324660, 0, 0, 0, 0, 0, 0,
  0, 28327945029, 31837000517, 36884325189, 40393380677, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2524594962, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22995390186023, group4_pathWords30, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords30.checked 22995390186023 = true from checked_of_cells (cells := group4_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, none, none, some w76, some w152, some w13, none, none,
  none, some w2, some w591, none, none, some w75, some w151, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w5618, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, none, none, none, some w914,
  some w80, some w982, none, none, none, none, none, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w2327, some w2663, none, none, none, none, none, none,
  none, some w1021, some w6067, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group4_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 0, 0, 591218950945, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 0, 591218950930,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 590459515990, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 0, 0, 0, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2539995922, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group4_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23003980120615, group4_pathWords31, 2, [0, 1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords31.checked 23003980120615 = true from checked_of_cells (cells := group4_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w76, some w423, some w13, none, none,
  none, some w2, none, some w119, none, some w75, none, some w12, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w852,
  none, some w630, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1601, some w1260, some w1707,
  some w80, some w141, none, none, some w17, some w51, some w15, some w1600, some w1259, some w1706, some w85, some w142,
  none, none, none, none, none, some w1321, some w424, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w772, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2433, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group4_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 591218950945, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 591218946340, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183521, 32374080289, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374080274,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891361, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558144804, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group4_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117112119, group4_pathWords32, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords32.checked 23399117112119 = true from checked_of_cells (cells := group4_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w147, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w4564, some w2667, some w2749, some w424, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, none, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12622
]
private def group4_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 591218950705, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183251,
  32374080019, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558144806
]⟩

private def group4_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117114007, group4_pathWords33, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords33.checked 23399117114007 = true from checked_of_cells (cells := group4_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w147, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w852,
  some w72, some w630, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w281, some w1707,
  some w353, some w141, none, none, some w17, some w51, some w15, some w1600, none, some w1706, some w363, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7382, some w583, some w919, none, none, none, none, none, none,
  some w8525, some w471, some w28627, none, none, none, none, none, none, none, none, some w8557,
  some w35, none, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5227
]
private def group4_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591218950705, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517982987860, 591218946340, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32373953569, 36951184161,
  40926290721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 0,
  36951184146, 40926290706, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951171381, 40930316869, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36409779286, 40930455846, 0, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group4_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117114135, group4_pathWords34, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords34.checked 23399117114135 = true from checked_of_cells (cells := group4_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w147, some w388, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w125, some w109,
  some w145, some w3878, some w565, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w225, none, some w951, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w12756, some w213, some w6444, some w2492, some w987, some w3161, some w3162,
  some w15307, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w15306, none,
  none, none, none, some w12779, none, some w2749, some w424, some w2297, some w16, some w176, none, none,
  none, none, some w4772, some w22, some w7359, some w15200, some w28628, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w12947, some w15199, some w28626, none, none, none, none, none, none, none, none, some w13046,
  some w3168, none, none, none, none, none, none, none, none, none, some w11532, some w2990,
  none, none, none, none, none, none, none, none, none, some w13198, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12474,
  none, none, none, none, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6416
]
private def group4_pathWords35 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690797140,
  517985415460, 591218807380, 654887498020, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 654887362870, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10109875761, 15729124641, 18699810353, 24319058721, 27793183777, 32374088481, 36410119201,
  40930468641, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40930468626, 0, 0, 0, 0, 17811736419, 0, 27793183251,
  32374080019, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 24319058724,
  27793174820, 32374088484, 36412207396, 40930468644, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32374071606, 36412072246, 40930451766, 0, 0, 0,
  0, 0, 0, 0, 0, 36948808551, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41425122936, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44326676361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168597793, 0, 0, 0,
  0, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589339940
]⟩

private def group4_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117116055, group4_pathWords35, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords35.checked 23399117116055 = true from checked_of_cells (cells := group4_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w100, some w59, some w2460, some w388, some w542, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w125, some w852,
  some w145, some w630, some w565, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w225, none, some w951, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w1601, some w3161, some w1707,
  some w15307, some w141, none, none, some w17, some w3823, some w2491, some w1600, some w3160, some w1706, some w15306, some w142,
  none, none, none, none, none, some w1321, some w424, some w1159, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w2021, some w15200, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w15199, some w18912, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12474,
  none, some w149, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23918, none, none, some w6416, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24887
]
private def group4_pathWords36 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690813985, 517983327265, 591218824225, 654885409825,
  728120906785, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444690936100,
  517985415460, 591218946340, 654887498020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 654887362870, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793183521, 32374088481, 36951184161,
  40930468641, 45507564321, 0, 0, 15729124674, 18699810354, 24319058706, 27793183506, 32374088466,
  36951184146, 40930468626, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374075684, 36412207396, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36412072246, 40930460214, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168597793, 0, 1737073441, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1738879268, 0, 0, 2589339940, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2589204790
]⟩

private def group4_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117116183, group4_pathWords36, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords36.checked 23399117116183 = true from checked_of_cells (cells := group4_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w147, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w2667, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w2659, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group4_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 591218950705, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 24319058451, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271585057, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group4_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399117179415, group4_pathWords37, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords37.checked 23399117179415 = true from checked_of_cells (cells := group4_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4768, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w4769, some w3269, some w2749, some w424, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, some w326, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11158
]
private def group4_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630744097, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18630744099, 23213998611, 27793183251,
  32374080019, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558145110
]⟩

private def group4_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399121306263, group4_pathWords38, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords38.checked 23399121306263 = true from checked_of_cells (cells := group4_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w987, some w1466, some w837,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w3269, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w2659, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group4_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27793183777, 32374080049, 36951184417,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 23213998611, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271585057, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group4_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399121371671, group4_pathWords39, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords39.checked 23399121371671 = true from checked_of_cells (cells := group4_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w3428, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w28, none, some w0, none, none, none, none, some w276, some w852,
  some w384, some w630, some w210, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w2490, some w1601, some w4342, some w1707,
  some w4007, some w141, none, none, some w17, some w3143, some w2489, some w1600, some w4785, some w1706, some w4819, some w142,
  none, none, none, none, none, some w1321, some w424, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w26785, some w2021, some w502, some w162, some w5586, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group4_pathWords40 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225587745, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 444690936100,
  508326064420, 591218946340, 662875681060, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 23213998881, 27793183521, 31770379041, 36951184161,
  41429730081, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27793183506, 31770379026,
  36951184146, 41429730066, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27287630116, 32374075684, 36345360676, 40926261540, 44400390436, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group4_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23399125500695, group4_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords40.checked 23399125500695 = true from checked_of_cells (cells := group4_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w76, some w110, some w13, none, none,
  none, some w2, none, some w119, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w1601, some w1260, some w1707,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1600, some w1259, some w1706, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w1322, some w1584, some w2603, none, none, none, none, none,
  none, some w752, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w17389, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, some w5221, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17677
]
private def group4_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 591218950945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793183521, 32374080289, 36951184161,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27793183506, 32374080274,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1738883873, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 2558140724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558141270
]⟩

private def group4_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23536556065575, group4_pathWords41, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords41.checked 23536556065575 = true from checked_of_cells (cells := group4_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, none, some w76, none, some w13, none, none,
  none, none, none, some w119, none, some w75, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w209, some w1282, some w9228, some w1260, some w6486,
  some w80, some w973, none, none, some w183, none, none, some w4779, some w1259, some w6485, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w1167, none, none, none,
  none, none, some w1599, some w168, none, some w1584, some w8575, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, some w17389, none, some w250, none, none, none, none, none, none, none, some w23920,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6404
]
private def group4_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18630613537, 23211909681, 27238441521, 32374080289, 36951114529,
  40926266145, 45507494689, 0, 0, 14049315234, 0, 0, 27793183794, 32374080274,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36345356596, 40925536564, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 1738883873, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 1738883858,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275554390
]⟩

private def group4_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23261678682663, group4_pathWords42, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords42.checked 23261678682663 = true from checked_of_cells (cells := group4_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1028, none, some w50, none, none, none, none,
  none, some w731, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w8703, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, some w3993,
  some w353, none, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w3992, some w363, some w88,
  none, none, none, none, none, some w1354, some w2169, some w1744, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w28024, some w1726, none, none, none, none, none, none, none,
  some w2121, some w1551, some w28441, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5763, none, none, none,
  none, some w4314, none, some w2436, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 590460621910, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 36899758881,
  40926290721, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374079779, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36903788869, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36409840726, 40704808022, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 980833298, 0, 0, 0,
  0, 2271585042, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23416296981007, group4_pathWords43, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords43.checked 23416296981007 = true from checked_of_cells (cells := group4_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w592, some w120, none, some w76, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, some w75, some w4426, some w12, none, none, none, none,
  some w195, some w63, none, some w28, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1142, some w1260, some w5268,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1128, some w1259, some w5267, some w85, some w204,
  none, none, none, none, some w1024, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390563105, 444690940705, 0, 591218950945, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 591218950930,
  654820655890, 728121033490, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  591218950675, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793179425, 32374080289, 36345365281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793179410, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 0, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23948872925751, group4_pathWords44, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords44.checked 23948872925751 = true from checked_of_cells (cells := group4_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1488, some w1, some w1235, some w415, some w1262, none, some w147, some w152, some w11, none, none,
  none, some w1234, none, some w1261, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, some w28, some w2462, some w0, none, none, none, none, some w7, some w852,
  none, some w630, some w122, some w67, none, none, none, none, none, some w1471, none, none,
  none, none, none, none, none, none, none, none, some w1492, none, some w9479, none,
  none, none, none, none, none, none, none, some w1493, none, none, none, none,
  none, none, none, none, none, none, some w1530, none, none, none, none, none,
  none, none, none, none, none, some w1563, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3524, some w14, some w1601, some w1976, some w1707,
  some w10280, some w141, none, none, some w17, some w2249, some w15, some w1600, some w1975, some w1706, some w10279, some w142,
  none, none, none, none, some w1024, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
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
private def group4_pathWords45 : PathTable 10 := ⟨#[
  0, 157463045425, 251665994785, 320385471265, 371390562865, 444690879265, 0, 591218950705, 654820287265,
  728121033265, 0, 0, 0, 320385471250, 0, 444690879250, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  591218950675, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 591218946340, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690866485, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984097110, 0, 654886179670, 0, 0, 0, 0,
  0, 0, 0, 0, 591164159335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662533527160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704931784585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 20024091953, 23211909921, 27793183521, 32374018849, 36951184161,
  40930399009, 45507564321, 0, 0, 15729124674, 20024091954, 23211909906, 27793183506, 32374018834,
  36951184146, 40930398994, 45507564306, 0, 0, 0, 0, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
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

private def group4_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨23948872925975, group4_pathWords45, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords45.checked 23948872925975 = true from checked_of_cells (cells := group4_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, some w1028, some w151, some w50, none, none, none, some w25,
  some w1010, some w731, none, some w1135, some w541, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w1920, some w292, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w2169, some w957, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group4_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 591218950450,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690940195, 0,
  591218950435, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374079794,
  36344996626, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374079779, 36344996371, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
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

private def group4_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24086311879183, group4_pathWords46, 3, [2, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords46.checked 24086311879183 = true from checked_of_cells (cells := group4_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, none, some w76, some w4427, some w13, none, none,
  none, some w2, some w591, some w119, none, some w75, some w4426, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1142, some w1260, some w5268,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1128, some w1259, some w5267, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, some w1767, none, none, none, none, none, none, none,
  some w336, some w1674, some w2505, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w10045, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 0, 591218950945, 654820655905,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 0, 591218950930,
  654820655890, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793179425, 32374080289, 36345365281,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 32374080274,
  36345365266, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40930251589, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36408734806, 40930260054, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2558149394, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24086311879207, group4_pathWords47, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords47.checked 24086311879207 = true from checked_of_cells (cells := group4_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells48 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12623
]
private def group4_pathWords48 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558144837
]⟩

private def group4_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739615, group4_pathWords48, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords48.checked 24498628739615 = true from checked_of_cells (cells := group4_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, none, some w712, some w75, some w4428, some w12, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w1985, some w630, some w13413, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w2293, some w5830,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w5829, some w85, some w142,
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
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 591218946340, 654888481060, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32374149921, 36413195041,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36413195026, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628739895, group4_pathWords49, 3, [7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords49.checked 24498628739895 = true from checked_of_cells (cells := group4_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, none, some w712, some w75, some w4428, some w12, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, some w8693, some w547,
  some w263, some w154, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w749, some w5830,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w2335, some w5829, some w85, some w204,
  none, none, none, none, some w319, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11389, some w10251, some w639, some w1196, none, none, none, none,
  none, some w87, some w21, some w618, some w583, some w2128, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4547, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group4_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 517986194245, 591218742085, 654825427525, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32374150177, 36413195041,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374137140, 36951171380, 40926589220, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 45507552069, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2558145093, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group4_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628741687, group4_pathWords50, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords50.checked 24498628741687 = true from checked_of_cells (cells := group4_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w390, some w147, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w1985, some w630, some w13413, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w2293, some w1707,
  some w15309, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, some w1706, some w15308, some w142,
  none, none, none, none, some w319, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w13004, some w162, some w365, none, none, none, none,
  none, some w87, some w9279, some w7382, some w28629, some w919, none, none, none, none, none, none,
  some w1283, some w471, some w11491, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w10052, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group4_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517986402865, 591218950705, 654825444385,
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
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374149921, 36951184161,
  40930530081, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  36951184146, 40930530066, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36413190436, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374137141, 36951171381, 40930517301, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36409779286, 40930333734, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2590322980, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group4_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628741911, group4_pathWords51, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords51.checked 24498628741911 = true from checked_of_cells (cells := group4_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, some w76, some w4429, some w13, none, none,
  none, some w2, none, none, some w712, some w75, some w4428, some w12, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w15128, some w5830,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w2335, some w5829, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w2544, some w10281, some w165, none, none, none, none,
  none, some w87, some w21, some w11428, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group4_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32374141985, 36413195041,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32374150194,
  36413195026, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36951175460, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36413051461, 40926122565, 45507555909, 0, 0, 0,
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
  0, 0, 0, 0, 2271416901, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group4_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628743735, group4_pathWords52, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords52.checked 24498628743735 = true from checked_of_cells (cells := group4_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w749, some w3162,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, none, some w319, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w2544, some w10281, some w165, none, none, none, none,
  none, some w87, some w21, some w11428, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group4_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374150177, 36410119201,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 0, 22588918179, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36951175460, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36413051461, 40926122565, 45507555909, 0, 0, 0,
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
  0, 0, 0, 0, 2271416901, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group4_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628745751, group4_pathWords53, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords53.checked 24498628745751 = true from checked_of_cells (cells := group4_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w746, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w6890, some w3653, some w277, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w639, none, none, none, none, none,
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
private def group4_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654885070420, 0, 0, 0, 0, 0, 0,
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
  27793174820, 32373941844, 36409779796, 40926589220, 0, 0, 0, 0, 0,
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

private def group4_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498628807191, group4_pathWords54, 3, [2, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords54.checked 24498628807191 = true from checked_of_cells (cells := group4_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells55 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w14643, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group4_pathWords55 : PathTable 10 := ⟨#[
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
  2275824673, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group4_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498629001751, group4_pathWords55, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group4_pathWords55.checked 24498629001751 = true from checked_of_cells (cells := group4_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w72, none, some w746, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w5250, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w14915, some w3269, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w23741, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, none, some w2433, none,
  none, none, none, none, none, none, none, none, some w4547
]
private def group4_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27181742641, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633687571, 23213998611, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1450874913, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558145093
]⟩

private def group4_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498632935959, group4_pathWords56, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords56.checked 24498632935959 = true from checked_of_cells (cells := group4_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2608, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  some w1715, none, some w1718, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12786, some w14, some w5250, some w749, some w3162,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w14915, some w3269, none, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w2544, some w10281, some w165, none, none, none, none,
  none, some w87, some w21, some w11428, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w4975, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24922
]
private def group4_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458464305, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  526538323540, 0, 663440406100, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626541601, 23211909921, 27181742641, 32374150177, 36410119201,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18633687571, 23213998611, 0,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36951175460, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36413051461, 40926122565, 45507555909, 0, 0, 0,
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
  0, 0, 0, 0, 2271416901, 2590184005, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591437096
]⟩

private def group4_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498632938007, group4_pathWords57, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords57.checked 24498632938007 = true from checked_of_cells (cells := group4_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, some w5250, some w749, some w837,
  some w4607, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w14915, some w3653, some w277, some w1271, some w2979, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6466, some w407, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14487, none, none, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, some w2433
]
private def group4_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 27181742641, 32374150177, 36951184417,
  40930530337, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633687571, 23263212051, 27181681059,
  32374150179, 36413194771, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 36946736724, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164603923, 0,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558144804
]⟩

private def group4_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24498632999447, group4_pathWords58, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords58.checked 24498632999447 = true from checked_of_cells (cells := group4_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w10431, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w118,
  some w8723, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w377, some w15, none, some w254, some w10229, some w3067, none,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2022, some w2544, some w10281, some w165, none, none, none, none,
  none, some w638, some w15140, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, none, some w17679, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9143
]
private def group4_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591218807365, 654888342085, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32374141220, 36951175460, 40930521380, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32654955077, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  0, 2558157601, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2539995667
]⟩

private def group4_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24515808612887, group4_pathWords59, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords59.checked 24515808612887 = true from checked_of_cells (cells := group4_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, some w147, some w3882, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w488, none, none, none, none, some w837,
  some w4607, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w7270, some w1759, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w9143, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group4_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 591218950705, 654888485425,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728006177, 0, 0, 0, 0, 36951184417,
  40930530337, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2306253601, 2557911841, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2539995667, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group4_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24515808674327, group4_pathWords60, 2, [0, 2, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords60.checked 24515808674327 = true from checked_of_cells (cells := group4_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w28, some w2225, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, some w13470, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w17972, some w488, some w14920, some w2441, none, some w749, some w837,
  some w418, some w41, none, none, some w17, some w14919, some w2594, none, none, some w246, some w6939, none,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w18220, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w18390, some w21, some w2448, some w5039, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w19166, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, none, some w1759, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9143, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25342
]
private def group4_pathWords61 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  591218950675, 654888485395, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 714376034200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548017, 15728006177, 18633814817, 23263212321, 0, 32374150177, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18633814802, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23263129892,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28612694597, 32373936709, 36950970949, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  0, 2557911841, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2539995667, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790531961
]⟩

private def group4_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24515808739863, group4_pathWords61, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords61.checked 24515808739863 = true from checked_of_cells (cells := group4_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, some w713, some w76, some w4429, some w13, none, none,
  none, none, none, none, some w712, some w75, some w4428, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w5084, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w525, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, none, some w2293, some w5830,
  some w80, some w141, none, none, some w183, some w11263, none, none, some w2292, some w5829, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9293, some w1524, none, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w1674, some w5845, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w4530, none, none,
  none, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6861
]
private def group4_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 517986403105, 591218950945, 654888485665,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 591218950930,
  654888485650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654884025430, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 0, 32374149921, 36413195041,
  40926266145, 45507564321, 0, 0, 14049315234, 18075847074, 0, 0, 32374149906,
  36413195026, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36350071636, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36408734806, 40930251606, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 712397873, 0, 0, 0, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586007160
]⟩

private def group4_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24361189786407, group4_pathWords62, 3, [0, 1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords62.checked 24361189786407 = true from checked_of_cells (cells := group4_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w977, some w1028, some w6572, some w50, none, none, none, some w25,
  some w1589, none, some w1038, some w1135, some w7005, some w56, none, none, none, none, some w27, none,
  some w401, none, some w6213, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w1540, some w15, none, some w1445, some w1903, some w7947, some w88,
  none, none, none, some w5518, some w111, none, some w1446, some w1744, some w10282, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w13003, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w1726, none, none, none, none, none, none, none,
  some w725, some w1551, some w4370, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7249, some w23655, none, none, none,
  some w3516, none, none, none, none, none, some w9106, none, none, none, some w8434, none,
  none, none, none, none, none, none, none, none, some w14699
]
private def group4_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517986402610, 591218950450,
  654888485170, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517986402595,
  591218950435, 654888485155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654885131860, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 23211909906, 0, 32374150162,
  36951184402, 40930530322, 45507564562, 0, 0, 0, 17556871715, 23211909651, 0,
  32374150163, 36951184403, 40930530323, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36409841236, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36409840726, 40930251862, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164419603, 1410759203,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  1450848788, 0, 0, 0, 2558145044, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2558140741
]⟩

private def group4_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨24636067694095, group4_pathWords63, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords63.checked 24636067694095 = true from checked_of_cells (cells := group4_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch84 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group4_seed0, group4_seed1, group4_seed2, group4_seed3, group4_seed4, group4_seed5, group4_seed6, group4_seed7, group4_seed8, group4_seed9, group4_seed10, group4_seed11, group4_seed12, group4_seed13, group4_seed14, group4_seed15, group4_seed16, group4_seed17, group4_seed18, group4_seed19, group4_seed20, group4_seed21, group4_seed22, group4_seed23, group4_seed24, group4_seed25, group4_seed26, group4_seed27, group4_seed28, group4_seed29, group4_seed30, group4_seed31, group4_seed32, group4_seed33, group4_seed34, group4_seed35, group4_seed36, group4_seed37, group4_seed38, group4_seed39, group4_seed40, group4_seed41, group4_seed42, group4_seed43, group4_seed44, group4_seed45, group4_seed46, group4_seed47, group4_seed48, group4_seed49, group4_seed50, group4_seed51, group4_seed52, group4_seed53, group4_seed54, group4_seed55, group4_seed56, group4_seed57, group4_seed58, group4_seed59, group4_seed60, group4_seed61, group4_seed62, group4_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
