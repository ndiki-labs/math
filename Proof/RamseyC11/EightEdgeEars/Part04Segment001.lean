module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group1_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w147, some w13412, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w11740, none, none, none, none, some w1952,
  some w1252, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w401, some w19718, some w6213, some w2570, none, none, none, none, none, some w4, none, some w11727,
  none, some w1177, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w13002, none, none,
  none, none, none, some w2741, some w6100, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w13058, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w13057, some w583, some w1676, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w5568, none, none, none, none, none, none, none, none, none, some w140, some w5288,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w14794
]
private def group1_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 591218950705, 654885143905,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  654885086530, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591214614100, 654885131860, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591218684485, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36409795906, 0, 0, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36951167780, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951167557, 40930316869, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2808164933
]⟩

private def group1_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605550615, group1_pathWords0, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords0.checked 22299605550615 = true from checked_of_cells (cells := group1_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w4415, some w746, some w790, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w3162,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w1967, some w319, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w2544, some w5846, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17587, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group1_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591214491220, 654885070420, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36410119201,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36951175460, 40930322004, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309448484, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group1_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605555735, group1_pathWords1, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group1_pathWords1.checked 22299605555735 = true from checked_of_cells (cells := group1_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, none, some w147, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, some w15672, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w2840, none, none, none, none, none, none, none, some w1454, none, some w15671, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, some w837,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w12800, some w3388, some w277, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w407, some w4809, none, none, none, none, none,
  none, some w146, some w21, some w2677, some w583, none, none, none, none, none, none, none,
  some w321, some w27851, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w9140, some w2433, none,
  none, none, none, none, none, none, none, some w24499, some w14700, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group1_pathWords2 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 654885070180, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 654885070150, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18876959139, 23155149219, 27181681059,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946736709, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779526, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2309448996, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 2309448741, 2558144805, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group1_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605557911, group1_pathWords2, 3, [3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords2.checked 22299605557911 = true from checked_of_cells (cells := group1_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w147, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w746, none, none, none, none, none, none, some w4, some w1244, some w1176,
  some w8066, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, none, some w837,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w1967, some w3388, some w277, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w5846, none, none, none, none, none,
  none, some w87, some w21, some w11425, some w583, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w14641, some w2433, none,
  none, none, none, none, none, none, none, some w2660, some w4547, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group1_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 654885070405, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18625300899, 23155149219, 27181681059,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40930322004, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409779781, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2275616340, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group1_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605559831, group1_pathWords3, 3, [3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords3.checked 22299605559831 = true from checked_of_cells (cells := group1_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w31738, some w746, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w8707, some w126, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, none,
  none, none, none, none, some w1741, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w15247, some w583, some w1241, none, none, none, none, none, none,
  some w96, some w471, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12480, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w24489, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group1_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591213569620, 654885070420, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591213569110, 654885069910, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 0, 22583675299, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950848069, 40930316869, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1411807793, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2309428004, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group1_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605518871, group1_pathWords4, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords4.checked 22299605518871 = true from checked_of_cells (cells := group1_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, some w7479, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5623, some w978, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, some w1706, some w11490, some w142,
  none, none, none, none, none, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w13056, some w1726, some w739, none, none, none, none, none, none,
  some w232, some w1551, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w17533, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group1_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591215596630, 654885131350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  36951184146, 40930333714, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950974789, 40930320709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2275628050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group1_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605615391, group1_pathWords5, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group1_pathWords5.checked 22299605615391 = true from checked_of_cells (cells := group1_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w51, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w3847, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group1_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group1_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605615511, group1_pathWords6, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords6.checked 22299605615511 = true from checked_of_cells (cells := group1_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, some w547,
  none, some w154, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w837,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, some w3283, some w85, some w204,
  none, none, none, none, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w10251, some w1239, some w1196, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w250, some w14702, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9139, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group1_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36951184417,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36951171380, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560481, 2558145569, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309435684, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group1_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605617207, group1_pathWords7, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords7.checked 22299605617207 = true from checked_of_cells (cells := group1_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w1994, some w319, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w4809, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, some w2433, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12622, some w2874, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group1_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40930316884, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 2558144804, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2558144806, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group1_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605617303, group1_pathWords8, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords8.checked 22299605617303 = true from checked_of_cells (cells := group1_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w19720, some w8067, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, some w9477, some w50, none, none, none, none,
  some w609, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, some w5623, some w978, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w11426,
  some w6146, none, none, none, none, some w51, some w15, none, none, some w1903, some w1091, some w88,
  none, none, none, some w1173, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w5020, some w1239, some w1451, none, none, none, none,
  none, some w239, some w86, some w13056, some w1726, some w739, none, none, none, none, none, none,
  some w232, some w1551, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group1_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 591215617345, 654885152065,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  654885078370, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 591215596630, 654885131350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36409861441,
  40922932545, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36951184402, 41397146642, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36947059220, 40922850900, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950974789, 40930320709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40922911830, 45507351638, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group1_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605617167, group1_pathWords9, 3, [7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords9.checked 22299605617167 = true from checked_of_cells (cells := group1_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w7478, some w388, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w3878, none, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w3162,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w11456, some w3067, some w1695,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w2544, some w11493, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group1_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591215875105, 654885409825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218807380, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36410119201,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36950992194, 40930338114, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36951175460, 40930338084, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group1_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605619351, group1_pathWords10, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords10.checked 22299605619351 = true from checked_of_cells (cells := group1_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w7478, some w388, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w3162,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w11456, some w3067, some w1695,
  none, none, none, none, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w2544, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9139, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group1_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591215875105, 654885409825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36410119201,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36950992194, 40930338114, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36951175460, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309435684, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group1_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605621271, group1_pathWords11, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group1_pathWords11.checked 22299605621271 = true from checked_of_cells (cells := group1_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w522, none, some w277, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w4809, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w12591, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w9139, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417
]
private def group1_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40930316884, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309448993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309435684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222
]⟩

private def group1_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605680791, group1_pathWords12, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords12.checked 22299605680791 = true from checked_of_cells (cells := group1_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w1189, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w6564, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, some w7479, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w5624, some w978, some w700,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, some w281, some w7931,
  some w4810, some w1335, none, none, some w17, some w51, some w203, some w692, some w851, some w7930, some w11490, some w1348,
  none, none, none, none, none, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w7929, some w1726, some w1675, none, none, none, none, none, none,
  some w232, some w28196, some w1708, some w7997, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491, some w17665, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group1_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591150871570,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591216644950, 654885131350, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 32373953569, 36951053089,
  40930333729, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373953554,
  36951053074, 40930333714, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36951040309, 40930320709, 45507420469, 0, 0, 0,
  0, 0, 0, 32373937238, 36951036758, 40923960150, 45507416918, 0, 0,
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
  0, 0, 0, 0, 0, 2269254486, 2557743958, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group1_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605746463, group1_pathWords13, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords13.checked 22299605746463 = true from checked_of_cells (cells := group1_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w76, none, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, some w281, some w7931,
  some w80, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w7930, some w85, some w1348,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w96, some w11457, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12502, some w4537, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w14670, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group1_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 32373953569, 36951053089,
  40926266145, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951053074, 40926266130, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36951040854, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450849313, 1699193633, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2309440053, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group1_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605746487, group1_pathWords14, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords14.checked 22299605746487 = true from checked_of_cells (cells := group1_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w630, some w746, some w67, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w31739, some w126, some w2099,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w202, some w6106, some w281, some w7931,
  some w4810, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w7930, none, some w1348,
  none, none, none, none, some w3056, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w3847, some w162, some w365, none, none, none, none,
  none, some w9226, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w1283, some w28199, some w5843, some w6969, none, none, none, none, none, none, none, some w10243,
  some w2024, none, none, none, none, none, none, none, none, none, some w10298, some w1769,
  none, none, none, none, none, none, none, none, none, some w10334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17310, some w4537, none, some w12574, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w14670, none, none, none, none,
  none, none, none, none, none, some w14628
]
private def group1_pathWords15 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591218946340, 654885070420, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216849190, 654885069910, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 22675039009, 26381687345, 32373953569, 36951053089,
  40930333729, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951053074, 0, 45507433234, 0, 0, 0, 0, 23123691939, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36951053094, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946928199, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395037304, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845306249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1445231153, 1699193633, 0,
  2275628065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2309440053, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269458726
]⟩

private def group1_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605748503, group1_pathWords15, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords15.checked 22299605748503 = true from checked_of_cells (cells := group1_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w147, none, some w11, none, none,
  some w26, some w2, some w1361, some w83, none, some w1028, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w694,
  some w13411, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, none, some w837,
  some w79, some w41, none, none, some w1478, some w359, some w203, some w2386, none, some w1903, some w124, some w88,
  none, none, none, none, none, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w18646, some w1726, none, none, none, none, none, none, none,
  some w1420, some w1551, some w18909, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  some w17313, none, none, some w17588, none, none, none, none, none, none, some w23711, none,
  none, some w24498, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9133
]
private def group1_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 654885131365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36409840741, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36409840726, 40930320710, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 1447535393, 0, 0,
  2309448737, 0, 0, 0, 0, 0, 0, 1447535378, 0,
  0, 2309448722, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275615045
]⟩

private def group1_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605754399, group1_pathWords16, 3, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords16.checked 22299605754399 = true from checked_of_cells (cells := group1_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w76, none, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w9468, some w126, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w448, none, some w837,
  some w80, some w41, none, none, some w17, some w51, some w203, some w692, none, some w3283, some w85, some w204,
  none, none, none, none, none, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w10249, some w583, some w1100, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12502, some w4537, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group1_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591214490710, 654885069910, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793175585, 0, 36951184417,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950905669, 40930316869, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450849313, 1699193633, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group1_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605811767, group1_pathWords17, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group1_pathWords17.checked 22299605811767 = true from checked_of_cells (cells := group1_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w147, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w2075, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w522, none, some w8486, none, some w28198, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w4809, none, none, none, none, none,
  none, some w146, some w21, some w1066, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w472, none, some w9140, none, none,
  none, none, none, none, none, some w1787, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w8417
]
private def group1_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27186993713, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 36951052819, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1737073444, 0, 2309448996, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222
]⟩

private def group1_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605746327, group1_pathWords18, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords18.checked 22299605746327 = true from checked_of_cells (cells := group1_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w1688, some w281, some w7931,
  some w4810, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w7930, none, some w1348,
  none, none, none, none, none, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w96, some w10250, some w1708, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w12574, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group1_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27173422881, 32373953569, 36951053089,
  40930333729, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951053074, 0, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36950905686, 40923960150, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2275628065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group1_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605811991, group1_pathWords19, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords19.checked 22299605811991 = true from checked_of_cells (cells := group1_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w147, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w2840, none, none, none, none, none, none, none, some w5, some w905, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, none, some w837,
  some w79, some w41, none, none, some w17, some w359, some w203, some w2386, none, none, none, none,
  none, none, none, none, some w3388, some w277, none, some w5561, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2677, some w583, none, none, none, none, none, none, none,
  some w321, some w10234, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w4547, none, none, none,
  none, none, none, none, none, some w11124, some w14701, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group1_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  0, 0, 0, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650950, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2558145093, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611206, 2558145094, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group1_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605819927, group1_pathWords20, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords20.checked 22299605819927 = true from checked_of_cells (cells := group1_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w5623, some w978, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w1903, some w1091, some w88,
  none, none, none, none, none, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w13056, some w1726, some w739, none, none, none, none, none, none,
  some w232, some w1551, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, some w17358,
  none, some w24464, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11095, none, some w9133, none, none, none, none,
  none, none, none, none, none, some w3261
]
private def group1_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591215596630, 654885131350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951184402, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950974789, 40930320709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 1699193618,
  0, 2309190674, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738744133, 0, 2275615045, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166
]⟩

private def group1_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605877279, group1_pathWords21, 3, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords21.checked 22299605877279 = true from checked_of_cells (cells := group1_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w202, some w6106, none, some w837,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, none, some w3056, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17310, some w4537, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w24492
]
private def group1_pathWords22 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 22675039009, 26381687345, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23123691939, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1445231153, 1699193633, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309435686
]⟩

private def group1_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605879319, group1_pathWords22, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group1_pathWords22.checked 22299605879319 = true from checked_of_cells (cells := group1_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w629, some w388, some w208, none, none,
  none, some w2, none, some w83, none, some w628, none, some w207, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w3389, none, some w3162,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, some w28201, some w1621, some w3692,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w28197, some w181, some w1923, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w4751, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24493, some w10035, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group1_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591216861985, 654885409825,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591216861970,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 26752873505, 0, 36410119201,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36951053874, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36951040310, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2269471521, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309440054, 2557747510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group1_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605881367, group1_pathWords23, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords23.checked 22299605881367 = true from checked_of_cells (cells := group1_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w6486,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w6485, some w85, some w993,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group1_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36951114529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group1_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606008631, group1_pathWords24, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords24.checked 22299606008631 = true from checked_of_cells (cells := group1_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w273, some w15, some w303, none, some w1706, none, some w142,
  none, none, none, some w522, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w9329, some w162, some w1626, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w12590, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417
]
private def group1_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222
]⟩

private def group1_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606008727, group1_pathWords25, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords25.checked 22299606008727 = true from checked_of_cells (cells := group1_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w9468, some w126, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w6486,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w6485, some w85, some w993,
  none, none, none, none, none, some w277, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w10249, some w583, some w1100, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1875, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w24490, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group1_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591214490710, 654885069910, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27181681059,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950905669, 40930316869, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2309431604, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group1_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606073911, group1_pathWords26, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group1_pathWords26.checked 22299606073911 = true from checked_of_cells (cells := group1_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w837,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w522, none, some w277, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w407, some w4809, none, none, none, none, none,
  none, some w146, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w11138, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w9140, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417
]
private def group1_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946736724, 40930316884, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444641, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2309448996, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222
]⟩

private def group1_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606074007, group1_pathWords27, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords27.checked 22299606074007 = true from checked_of_cells (cells := group1_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w273, some w15, some w303, none, some w1706, none, some w142,
  none, none, none, none, none, some w277, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w10250, some w1068, some w1195, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w12590, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17586
]
private def group1_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36950905686, 40930321494, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309432150
]⟩

private def group1_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606074135, group1_pathWords28, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords28.checked 22299606074135 = true from checked_of_cells (cells := group1_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w273, some w15, some w303, none, some w1706, none, some w142,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w12590, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group1_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group1_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606139671, group1_pathWords29, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords29.checked 22299606139671 = true from checked_of_cells (cells := group1_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w837,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, none, none, some w277, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w11138, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6391, none, some w9139, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group1_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2309444641, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702506788, 0, 2309435684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group1_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606204951, group1_pathWords30, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords30.checked 22299606204951 = true from checked_of_cells (cells := group1_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w76, none, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, none, some w6486,
  some w80, some w973, none, none, some w17, some w273, some w203, some w303, none, some w6485, some w85, some w993,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3806, some w4537, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group1_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468637985, 1699193633, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group1_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606270519, group1_pathWords31, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords31.checked 22299606270519 = true from checked_of_cells (cells := group1_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w281, some w7931,
  some w4810, some w1335, none, none, some w17, some w273, some w203, some w303, none, some w7930, none, some w1348,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w96, some w11457, some w1708, some w2551, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, some w6391, none, some w1476, none, none,
  none, none, none, none, none, some w3259, none, some w14670, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group1_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 32373953569, 36951053089,
  40930333729, 45507433249, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36951053074, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36951040854, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 1702506788, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2309440053, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group1_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299606270743, group1_pathWords32, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords32.checked 22299606270743 = true from checked_of_cells (cells := group1_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2608, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w1715, some w3878, some w1718, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w12786, some w14, some w5250, some w1673, some w3162,
  some w11492, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w4769, some w3269, none, some w18536, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w2544, some w11493, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442
]
private def group1_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458464305, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  526538323540, 591218807380, 663440406100, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626541601, 23211909921, 27181742641, 32373957921, 36410119201,
  40930338081, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18630744099, 23213998611, 0,
  32908658019, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36951175460, 40930338084, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660
]⟩

private def group1_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609682583, group1_pathWords33, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords33.checked 22299609682583 = true from checked_of_cells (cells := group1_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w439, some w4833, some w3, none, some w797, some w627, some w76, some w485, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, some w664,
  none, none, none, none, none, none, none, none, none, none, some w2222, none,
  none, some w97, some w62, none, none, none, none, none, none, some w1856, none, none,
  none, none, none, none, none, none, none, none, some w1714, some w9468, some w1717, some w758,
  none, none, none, none, none, none, none, none, none, some w325, none, none,
  none, none, none, none, none, none, some w212, none, none, none, none, none,
  none, none, none, none, none, some w1023, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w12852, none, some w9331,
  some w80, some w2764, none, none, some w12763, some w51, some w15, some w1550, some w1619, some w3283, some w85, some w204,
  none, none, none, some w4769, some w3269, none, none, none, none, some w13241, none, none,
  none, none, some w12831, some w12883, none, some w407, some w343, some w326, none, none, none, none,
  none, some w12884, some w12960, some w10249, some w13155, some w1100, none, none, none, none, none, none,
  some w15142, some w28194, some w1175, some w13207, none, none, none, none, none, none, none, none,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w15357, some w13205,
  none, none, none, none, none, none, none, none, none, some w15429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2163, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11146, some w25377, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group1_pathWords34 : PathTable 10 := ⟨#[
  0, 174390137905, 224789174305, 298089816865, 0, 434926880545, 508219267105, 591218950945, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 298091905555, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371423977780, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  445225505605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526538323030, 591214490710, 663440405590, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 663410192680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958432905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27182921761, 0, 36951184433,
  40926266145, 43827755041, 0, 0, 14049323394, 18630613554, 23211909906, 27182930034, 31763704194,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 18630744099, 23213998611, 0,
  0, 0, 0, 45502391619, 0, 0, 0, 0, 23213998644,
  27826594100, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27826594629, 32908645189, 36950905669, 41465025349, 45507285829, 0, 0, 0,
  0, 0, 0, 32908653654, 36950914134, 40921805910, 44965114966, 0, 0,
  0, 0, 0, 0, 0, 0, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41463137064, 44934902056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934902409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891633, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2552312918, 2803971158, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group1_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609743911, group1_pathWords34, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords34.checked 22299609743911 = true from checked_of_cells (cells := group1_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4768, some w14, some w5250, some w2598, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w4769, some w3269, some w277, some w248, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w4809, some w326, none, none, none, none,
  none, some w146, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w12591, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9140
]
private def group1_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630744097, 23211909921, 27181742641, 31761930801, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630744099, 23213998611, 27181681059,
  31763630499, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 40930316884, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309448996
]⟩

private def group1_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609744023, group1_pathWords35, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group1_pathWords35.checked 22299609744023 = true from checked_of_cells (cells := group1_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w746, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w14, some w5250, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w4769, some w3269, some w277, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w5846, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14641, some w2433, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group1_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 23211909921, 27181742641, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630744099, 23213998611, 27181681059,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40930322004, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275616340, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group1_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609745943, group1_pathWords36, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group1_pathWords36.checked 22299609745943 = true from checked_of_cells (cells := group1_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2608, some w182, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w1715, some w4415, some w1718, some w790, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12786, some w14, some w5250, none, some w3162,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w4769, some w3269, some w277, some w18536, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w18535, some w2544, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17854
]
private def group1_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458464305, 434906896945, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  526538323540, 591214491220, 663440406100, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626541601, 23211909921, 27181742641, 0, 36410119201,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18630744099, 23213998611, 27181681059,
  32908658019, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32908654164, 36951175460, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2808287881
]⟩

private def group1_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609747991, group1_pathWords37, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords37.checked 22299609747991 = true from checked_of_cells (cells := group1_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w664,
  none, some w1953, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4768, some w202, some w26728, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w4769, some w18180, some w26729, some w248, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w1692, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w3411, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w751, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7811
]
private def group1_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 434993988115, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744097, 22675039009, 27187124257, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18630744099, 22677127699, 27187124259,
  31763630499, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2271560241, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2591446056
]⟩

private def group1_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299610006039, group1_pathWords38, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords38.checked 22299610006039 = true from checked_of_cells (cells := group1_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w11654, some w3428, none, some w147, some w38, some w11, none, none,
  some w26, some w313, some w11653, some w30759, none, some w1028, some w354, some w50, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w6539, none,
  none, some w7479, none, some w397, none, none, none, none, none, some w6548, none, none,
  none, none, none, none, none, none, none, none, some w6557, none, some w6577, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6095, some w2490, some w26941, some w10197, some w1707,
  some w11539, some w141, none, none, some w17, some w3143, some w2489, some w26940, some w27485, some w1706, some w28934, some w142,
  none, none, none, none, none, none, none, some w1744, some w16, some w93, none, none,
  none, none, some w12832, some w12886, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w15050, some w12962, none, some w13157, none, none, none, none, none, none, none,
  some w15144, some w1551, some w15358, some w13209, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w15356, some w2680,
  none, none, none, none, none, none, none, none, none, some w15428, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23921,
  none, none, some w1615, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3515
]
private def group1_pathWords39 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 371423982145, 445225587745, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 251665994770, 298091905810, 371423981890, 445225587730, 0, 591218950450,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423982100, 0,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  445225574725, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539428950, 0, 663441511510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630744113, 23213998881, 27826598465, 32908727329, 36951184161,
  41465107489, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27826598210, 32908727314,
  36951184146, 41465107474, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265875, 45507564563, 0, 0, 0, 0, 23213998868,
  27826598420, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27826598213, 32908714309, 0, 41465094469, 0, 0, 0, 0,
  0, 0, 0, 32908710998, 36409840726, 41465091158, 44966220886, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136568, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894473, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1739162386,
  0, 0, 2557891346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553418838
]⟩

private def group1_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613872927, group1_pathWords39, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords39.checked 22299613872927 = true from checked_of_cells (cells := group1_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w314, none, some w30758, none, none, none, none, none, none,
  some w26, some w313, none, some w30757, none, some w1028, some w354, some w50, none, none, none, some w30175,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w6539, some w3706,
  none, some w6567, some w2842, some w580, none, none, none, none, none, some w6548, none, none,
  none, none, none, none, none, none, none, none, some w6557, none, some w6577, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w10455, none, none, none, none, none,
  none, none, none, none, none, some w10471, none, none, none, none, none, none,
  none, none, none, none, none, some w12755, some w213, some w6095, some w2490, none, some w27484, some w7933,
  some w1727, some w1037, none, none, none, some w3143, some w2489, none, some w27483, some w18548, some w124, some w771,
  none, none, none, none, none, none, none, some w2297, some w123, some w176, none, none,
  none, none, some w12832, some w12886, some w15143, some w27553, some w1116, some w3294, none, none, none, none,
  none, some w12885, some w12962, none, some w13157, none, none, none, none, none, none, none,
  some w12961, some w1551, some w13156, some w13209, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w13153, some w19176,
  none, none, none, none, none, none, none, none, none, some w13204, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w12691, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24925, some w10077,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17856
]
private def group1_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298091905825, 0, 445225575745, 0, 0, 0,
  0, 0, 0, 251665994770, 298091905810, 0, 445225571410, 0, 591218950450,
  662372242450, 728121033010, 0, 0, 0, 279800424835, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371423982100, 445225570900,
  0, 591218942740, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  445225574725, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539428950, 0, 663441511510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 663410184760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958306185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040809521, 15729124641, 18630744113, 23213998881, 0, 32908715329, 36951183921,
  41398265121, 45507564081, 0, 0, 0, 18630744114, 23213998866, 0, 32908710994,
  35340571666, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23213998868,
  27826598420, 32908710484, 35340571156, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27826598181, 32908714309, 0, 41465094469, 0, 0, 0, 0,
  0, 0, 0, 32908710486, 36409840726, 41465090646, 44966220886, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41463128376, 44934894136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934763401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2808430898, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568404, 2808423188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808423305
]⟩

private def group1_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613872783, group1_pathWords40, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords40.checked 22299613872783 = true from checked_of_cells (cells := group1_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w3700, some w3428, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  some w885, some w630, some w886, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18080, some w2490, none, some w10197, some w1707,
  some w11539, some w141, none, none, some w17, some w3143, some w2489, some w15051, none, some w1706, some w267, some w142,
  none, none, none, none, some w11291, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, some w27487, some w3847, some w162, some w365, none, none, none, none,
  none, some w3397, some w2891, some w7382, some w2898, some w919, none, none, none, none, none, none,
  some w27486, some w471, some w28935, some w2991, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w14797, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12688
]
private def group1_pathWords41 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 361422821425, 445225587745, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  526539368020, 591218946340, 663441450580, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825437745, 23213998881, 0, 32908727329, 36951184161,
  41465107489, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27826599234, 0,
  36951184146, 41398265154, 45507564306, 0, 0, 0, 0, 22588926339, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 32908727844, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36951171381, 41465090629, 45507551541, 0, 0, 0,
  0, 0, 0, 32908727334, 36409779286, 41465107494, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2810401825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808222601
]⟩

private def group1_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613874967, group1_pathWords41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords41.checked 22299613874967 = true from checked_of_cells (cells := group1_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w13289, none, none, some w147, some w38, some w11, none, none,
  none, some w313, some w13288, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  some w885, none, some w886, none, none, none, none, none, none, some w175, some w31207, none,
  some w32286, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w17979, some w599, some w18131, some w2490, none, none, some w5011,
  some w3681, some w283, none, none, some w17, some w18130, some w2489, none, none, none, some w267, none,
  none, none, none, none, some w11291, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w3826, some w2888, some w12963, some w3405, some w15359, some w13208, none, none, none, none,
  none, some w3397, some w2891, some w11425, some w2898, some w29620, none, none, none, none, none, none,
  some w18537, some w471, some w19018, some w2991, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w19016, some w2680,
  none, none, none, none, none, none, none, none, none, some w19174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w7281, none,
  none, none, none, none, none, none, none, none, some w12635
]
private def group1_pathWords42 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 362516415265, 0, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 362516415250, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  526539368020, 0, 663441450580, 0, 0, 0, 0, 0, 0,
  445225570885, 526539368005, 0, 663441450565, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772374065, 15729124385, 18919031585, 23213998881, 0, 0, 35340571681,
  41398264865, 43896951841, 0, 0, 15729124674, 18919031570, 23213998866, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 22588926339, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23213998884,
  27826598180, 32908715604, 36409779796, 41465095764, 44966159956, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36409779781, 41465090629, 44966159941, 0, 0, 0,
  0, 0, 0, 32908710470, 36409779286, 41465090630, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41463062840, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44933714825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2591568164, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2591568453
]⟩

private def group1_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613882903, group1_pathWords42, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords42.checked 22299613882903 = true from checked_of_cells (cells := group1_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w792, some w797, none, some w76, some w38, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w97, none, some w814, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w9468, some w180, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w2490, some w18366, none, some w5011,
  some w80, some w283, none, none, some w17, some w3143, some w2489, some w1550, none, some w3283, some w85, some w204,
  none, none, none, none, none, some w11316, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w3397, some w2891, some w10249, some w2898, some w1100, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w24927, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17858
]
private def group1_pathWords43 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 371423982625, 434926880545, 0, 591218950945, 662372242465,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591214490710, 663441450070, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 23213998881, 27826598945, 0, 35340571681,
  40926266145, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 27182930034, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181689219,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36950905669, 41465090629, 45507285829, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2591568929, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431497
]⟩

private def group1_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613938231, group1_pathWords43, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords43.checked 22299613938231 = true from checked_of_cells (cells := group1_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w3700, some w5061, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  some w885, some w97, some w886, some w814, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18080, some w2490, none, none, some w5011,
  some w79, some w283, none, none, some w17, some w3143, some w2489, none, none, none, some w267, none,
  none, none, none, some w26165, some w11291, some w11316, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, some w12963, some w3405, some w15359, some w13208, none, none, none, none,
  none, some w3397, some w2891, some w284, some w2898, some w2127, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w17861,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12688
]
private def group1_pathWords44 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 361422821425, 434907027505, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  526539368020, 591146415700, 663441450580, 728048498260, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825437745, 23213998881, 0, 0, 35340571681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18625309059, 22588926339, 27181689219,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 32908715604, 36409779796, 41465095764, 44966159956, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36946650981, 41465090629, 45503031141, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2810390100, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808222601
]⟩

private def group1_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299613940247, group1_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords44.checked 22299613940247 = true from checked_of_cells (cells := group1_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1243, none, some w1189, some w38, some w5920, none, none,
  none, some w313, none, some w1242, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w630, none, some w67, none, none, none, none, none, some w175, none, some w127,
  none, some w568, none, none, none, none, none, none, some w179, some w5624, some w180, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w10128, some w18275, some w10197, some w7931,
  some w11539, some w1335, none, none, some w17, some w3143, some w10127, some w12853, none, some w7930, some w267, some w1348,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3397, some w2891, some w7929, some w2898, some w1675, none, none, none, none, none, none,
  some w3837, some w11457, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w4754, some w14797, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9149, some w25381, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11204
]
private def group1_pathWords45 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434993988385, 0, 591150871585, 662372242465,
  728052954145, 0, 0, 0, 298091905810, 0, 434993988370, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 526539367510, 591216644950, 663441450070, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 22677127969, 27187124273, 32908727329, 36951053089,
  41465107489, 45507433249, 0, 0, 15729124674, 18630744114, 22677127954, 27187124274, 0,
  36951053074, 41398265154, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36951040309, 41465090629, 45507420469, 0, 0, 0,
  0, 0, 0, 32908715094, 36951040854, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557760289, 2810401825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557748054, 2806125398, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806125449
]⟩

private def group1_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614135063, group1_pathWords45, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords45.checked 22299614135063 = true from checked_of_cells (cells := group1_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w30387, some w1243, none, some w147, some w38, some w11, none, none,
  none, some w313, some w30386, some w1242, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, none, none, none, none, none, none, none, none, some w175, some w13361, some w127,
  some w13436, some w568, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w17979, some w599, some w18131, some w10128, some w26654, none, some w5011,
  some w3681, some w283, none, none, some w17, some w18130, some w10127, some w26653, none, none, some w267, none,
  none, none, none, none, none, none, none, some w5561, some w16, some w445, none, none,
  none, none, some w3826, some w2888, none, none, none, none, none, none, none, none,
  none, some w3397, some w2891, some w11424, some w2898, some w29619, none, none, none, none, none, none,
  some w18537, some w471, some w19018, some w2991, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w19016, some w2680,
  none, none, none, none, none, none, none, none, none, some w19174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7255, none, none, none, some w193, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12635, some w25402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11204
]
private def group1_pathWords46 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 370569478945, 434993988385, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 370569478930, 434993988370, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 526539367525, 591146403685, 663441450085, 728048486245, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772374065, 15729124385, 18919031585, 22677127969, 26972095265, 0, 35340571681,
  41398264865, 43896951841, 0, 0, 15729124674, 18919031570, 22677127954, 26972095250, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36409779301, 41465090629, 44966159461, 0, 0, 0,
  0, 0, 0, 32908710470, 36409779286, 41465090630, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41463062840, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44933714825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447527201, 0, 0,
  0, 2557891617, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2591568453, 2810384965, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806125449
]⟩

private def group1_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614142999, group1_pathWords46, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords46.checked 22299614142999 = true from checked_of_cells (cells := group1_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1243, none, some w147, some w38, some w11, none, none,
  none, some w313, none, some w1242, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w97, none, some w814, none, none, none, none, none, some w175, none, some w127,
  none, some w568, none, none, none, none, none, none, some w179, some w905, some w180, some w6597,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w10128, some w18275, none, some w5011,
  some w79, some w283, none, none, some w17, some w3143, some w10127, some w12853, none, none, some w267, none,
  none, none, none, none, none, some w11316, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w3397, some w2891, some w1692, some w2898, some w9404, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11204
]
private def group1_pathWords47 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434993988385, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 434993988370, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  445225570885, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 526539367510, 591146415190, 663441450070, 728048497750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 22677127969, 27187124273, 0, 35340571681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630744114, 22677127954, 27187124274, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 27181689219,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36946650949, 41465090629, 45503031109, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806125449
]⟩

private def group1_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614200343, group1_pathWords47, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group1_pathWords47.checked 22299614200343 = true from checked_of_cells (cells := group1_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w792, some w30610, none, some w76, some w38, some w13, none, none,
  none, some w313, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w8013,
  none, none, none, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w185, some w180, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12751, some w414, some w11276, some w2490, some w11323, none, some w6486,
  some w80, some w973, none, none, some w17, some w11275, some w2489, some w11322, none, some w6485, some w85, some w993,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w12838, some w2888, none, none, none, none, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w13152, some w2680,
  none, none, none, none, none, none, none, none, none, some w13203, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w2738, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14793
]
private def group1_pathWords48 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 371423982625, 435848492065, 0, 591218950945, 662372242465,
  728121033505, 0, 0, 0, 298091905810, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 435848491300,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591146403190, 663441450070, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755596849, 15729120289, 18650596129, 23213998881, 27240530721, 0, 36951114529,
  40926266145, 45507494689, 0, 0, 15729124674, 18650596114, 23213998866, 27240530706, 0,
  36951114514, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23531630884,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41462014264, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44916937609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557821729, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2807309193
]⟩

private def group1_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614396983, group1_pathWords48, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords48.checked 22299614396983 = true from checked_of_cells (cells := group1_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w3428, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w8013,
  none, some w630, none, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w185, some w180, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12751, some w414, some w11276, some w2490, some w11323, some w10197, some w1707,
  some w11539, some w141, none, none, some w17, some w11275, some w2489, some w11322, none, some w1706, some w267, some w142,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w12838, some w2888, none, some w9329, some w162, some w1626, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w13152, some w2680,
  none, none, none, none, none, none, none, none, none, some w13203, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w772, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14793
]
private def group1_pathWords49 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225587745, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 435848491300,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591146403190, 663441450070, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755596849, 15729120289, 18650596129, 23213998881, 27240530721, 32908727329, 36951184161,
  41465107489, 45507564321, 0, 0, 15729124674, 18650596114, 23213998866, 27240530706, 0,
  36951184146, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23531630884,
  27826598180, 0, 36951109924, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41462014264, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44916937609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557891361, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2807309193
]⟩

private def group1_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614397207, group1_pathWords49, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords49.checked 22299614397207 = true from checked_of_cells (cells := group1_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w5061, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w8013,
  none, some w97, none, some w814, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w185, some w180, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12751, some w414, some w11276, some w2490, some w11323, none, some w5011,
  some w2343, some w283, none, none, some w17, some w11275, some w2489, some w11322, none, none, some w267, none,
  none, none, none, none, none, some w11316, none, some w3846, some w16, some w333, none, none,
  none, none, some w12838, some w2888, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w3397, some w2891, some w284, some w2898, some w2127, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w13152, some w2680,
  none, none, none, none, none, none, none, none, none, some w13203, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14793
]
private def group1_pathWords50 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434907027505, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 435848491300,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591146403190, 663441450070, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755596849, 15729120289, 18650596129, 23213998881, 27240530721, 0, 35340571681,
  41398260769, 43896951841, 0, 0, 15729124674, 18650596114, 23213998866, 27240530706, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 27181689219,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23531630884,
  27826598180, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36946650981, 41465090629, 45503031141, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41462014264, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44916937609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2807309193
]⟩

private def group1_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614462487, group1_pathWords50, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords50.checked 22299614462487 = true from checked_of_cells (cells := group1_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1243, none, some w147, some w38, some w11, none, none,
  none, some w313, none, some w1242, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w8013,
  none, none, none, none, none, none, none, none, none, some w175, none, some w127,
  none, some w568, none, none, none, none, none, none, some w179, some w1560, some w180, some w8089,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12751, some w414, some w11276, some w10128, some w11323, none, some w5011,
  some w2343, some w283, none, none, some w17, some w11275, some w10127, some w11322, none, none, some w267, none,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w12838, some w2888, none, none, none, none, none, none, none, none,
  none, some w3397, some w2891, some w1066, some w2898, some w5874, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w13152, some w2680,
  none, none, none, none, none, none, none, none, none, some w13203, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11204
]
private def group1_pathWords51 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434993988385, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 434993988370, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 435848491300,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 526539367510, 591146403670, 663441450070, 728048486230, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755596849, 15729120289, 18650596129, 22677127969, 27240530721, 0, 35340571681,
  41398260769, 43896951841, 0, 0, 15729124674, 18650596114, 22677127954, 27240530706, 0,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23531630884,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36946724709, 41465090629, 45503104869, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41462014264, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44916937609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806125449
]⟩

private def group1_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299614659095, group1_pathWords51, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords51.checked 22299614659095 = true from checked_of_cells (cells := group1_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w367, some w440, some w76, some w2313, some w13, none, none,
  none, some w2, none, some w366, none, some w75, none, some w12, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w7878, some w10199, some w1707,
  some w80, some w141, none, none, some w17, some w51, some w15, some w7877, some w10198, some w1706, some w85, some w142,
  none, none, none, none, none, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1069, none, none, none, none, none, none, none, some w115,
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
  none, some w1107
]
private def group1_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 445225714465, 508292641825, 591218950945, 654285878305,
  728121033505, 0, 0, 0, 298089816850, 0, 445225714450, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27826606881, 32908854049, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27826606866, 32908854034,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774138486, 0, 0,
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
  0, 2735883657
]⟩

private def group1_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038775, group1_pathWords52, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords52.checked 22299639038775 = true from checked_of_cells (cells := group1_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w11681, none, some w1028, none, some w50, none, none, none, some w476,
  none, some w15566, none, some w1135, none, some w56, none, none, none, none, some w27, some w19511,
  some w699, some w6567, some w11734, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w18369, some w275, some w7933,
  some w4001, some w1037, none, none, none, some w51, some w15, some w11340, some w289, some w1903, some w4174, some w88,
  none, none, none, none, none, some w8498, some w18539, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w11327, some w18538, some w11399, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w159, some w1551, some w2125, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, some w23846,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113
]
private def group1_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 445225713970, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 445225713955, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 445225706260,
  508292641300, 591218942740, 654285877780, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27826606641, 31768290081, 36951183921,
  40892867361, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27826607122, 31768290066,
  36951184402, 40892867346, 45507564562, 0, 0, 0, 0, 0, 27826606611,
  32908853539, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27254206996, 32908845844, 35810587156, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 1703387922,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516
]⟩

private def group1_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038607, group1_pathWords53, 3, [1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords53.checked 22299639038607 = true from checked_of_cells (cells := group1_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w7878, some w275, some w1707,
  some w4001, some w141, none, none, some w17, some w51, some w15, some w7877, some w289, some w1706, some w4174, some w142,
  none, none, none, some w522, none, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w8394, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538
]
private def group1_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27826606881, 31768290081, 36951184161,
  40892867361, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27826606866, 31768290066,
  36951184146, 40892867346, 45507564306, 0, 0, 0, 17807411619, 0, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1703387937, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116
]⟩

private def group1_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639038871, group1_pathWords54, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords54.checked 22299639038871 = true from checked_of_cells (cells := group1_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1453, some w1543, some w147, some w6568, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1824,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w12797, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w4174, none,
  none, none, none, some w14927, some w12841, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w6511, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w8394, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11086
]
private def group1_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 445225714225, 507415927345, 591218950705, 654246836785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298662191635, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18666386977, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 18666386979, 23784284691, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43774277716, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1703387937, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387940
]⟩

private def group1_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639040663, group1_pathWords55, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group1_pathWords55.checked 22299639040663 = true from checked_of_cells (cells := group1_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1543, some w147, some w6568, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1824,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25838, some w25973, some w12797, some w14, some w7878, some w275, some w1707,
  some w4001, some w141, none, none, some w17, some w51, some w15, some w7877, some w289, some w1706, some w4174, some w142,
  none, none, none, some w14927, some w12841, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7382, some w583, some w919, none, none, none, none, none, none,
  some w27496, some w471, some w28943, some w1069, none, none, none, none, none, none, none, some w1468,
  some w35, some w7993, none, none, none, none, none, none, none, none, some w28918, some w37,
  none, none, none, none, none, none, none, none, none, some w29592, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w14771, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5227
]
private def group1_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 507415927345, 591218950705, 654246836785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298662191635, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10329097521, 14371419681, 18666386977, 23211909921, 27826606881, 31768290081, 36951184161,
  40892867361, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27826606866, 31768290066,
  36951184146, 40892867346, 45507564306, 0, 0, 0, 18666386979, 23784284691, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951171381, 40930316869, 45507551541, 0, 0, 0,
  0, 0, 0, 32908849446, 36409779286, 41465229606, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41462928216, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44931560841, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2740483617, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group1_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639040791, group1_pathWords56, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords56.checked 22299639040791 = true from checked_of_cells (cells := group1_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w3074, some w1, some w1628, none, some w100, some w59, some w2460, some w388, some w542, none, none,
  none, some w1627, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w570, some w4195,
  some w236, some w630, some w237, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w466, none, some w467, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w1012, none, none, none, none, none,
  none, none, none, none, none, some w2777, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26199, some w26557, some w7878, some w27499, some w1707,
  some w28946, some w141, none, none, some w17, some w26200, some w26556, some w7877, some w27498, some w1706, some w28945, some w142,
  none, none, none, none, none, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w26558, some w4148, some w8527, some w2544, some w162, some w29626, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w27497, some w471, some w28944, some w29625, none, none, none, none, none, none, none, some w115,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w28920, some w29593,
  none, none, none, none, none, none, none, none, none, some w29596, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w772, some w25406, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7274, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group1_pathWords57 : PathTable 10 := ⟨#[
  0, 156105340465, 251665994785, 298662191905, 0, 444690813985, 517983327265, 591218824225, 654885409825,
  728120906785, 0, 0, 0, 298662191890, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 380548559140, 445225709860,
  526541795620, 591218946340, 663443878180, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 526541660470, 0, 663443743030, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 663407895640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718921680265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18666386993, 23784284961, 27826606881, 32908862241, 36951184161,
  41465242401, 45507564321, 0, 0, 15729124674, 18666386994, 23784284946, 27826606866, 32908862226,
  36951184146, 41465242386, 45507564306, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23784284964,
  27254206756, 32908849444, 36951175460, 40926261540, 44968587556, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32908853814, 36409779286, 41465233974, 44968452406, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41462998104, 44932605016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44932679049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2557891361, 2810536737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555785508, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group1_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639042839, group1_pathWords57, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords57.checked 22299639042839 = true from checked_of_cells (cells := group1_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w1443, some w14, some w7878, some w275, some w1707,
  some w4001, some w141, none, none, some w17, some w51, some w15, some w7877, some w289, some w1706, some w4174, some w142,
  none, none, none, some w18108, none, some w18299, some w3281, some w1159, some w16, some w2682, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w583, none, none, none, none, none, none, none,
  some w96, some w10250, some w1068, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w2897, some w37,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w12561, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group1_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18583488289, 23211909921, 27826606881, 31768290081, 36951184161,
  40892867361, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27826606866, 31768290066,
  36951184146, 40892867346, 45507564306, 0, 0, 0, 18666385939, 0, 27256320531,
  32908853779, 36951184419, 40926265875, 45505475091, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36950905686, 40930321494, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2238161697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group1_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639104279, group1_pathWords58, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords58.checked 22299639104279 = true from checked_of_cells (cells := group1_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w19476,
  some w112, none, some w1016, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17974, some w18052, some w14926, some w14, some w15018, some w275, some w837,
  some w4001, some w2153, none, none, some w17, some w14925, some w15, some w15017, some w289, some w246, some w4174, some w2173,
  none, none, none, none, none, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w18228, some w4148, some w956, some w3534, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w19015, some w37,
  none, none, none, none, none, none, none, none, none, some w19173, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, some w2433, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group1_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436101132580,
  508292641060, 0, 654285877540, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756583729, 14941705249, 18666386209, 23211909921, 27256320801, 31768290081, 36951184417,
  40892867361, 45505475361, 0, 0, 15729124674, 18666386194, 23211909906, 27256320786, 31768290066,
  36947060034, 40892867346, 45505475346, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23784272164,
  27254206756, 31768290084, 35810586916, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41459721304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44880250249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 2558144804, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group1_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639169559, group1_pathWords59, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords59.checked 22299639169559 = true from checked_of_cells (cells := group1_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w1189, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w25799, some w25972, some w26261, some w202, some w7878, some w2254, some w7931,
  some w18864, some w1335, none, none, some w17, some w26260, some w203, some w7877, some w2253, some w7930, some w18863, some w1348,
  none, none, none, none, some w18229, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w96, some w11457, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w35, some w10361, none, none, none, none, none, none, none, none, some w28917, some w3854,
  none, none, none, none, none, none, none, none, none, some w29589, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group1_pathWords60 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9792226609, 14371419169, 19236672289, 22675039009, 27826606881, 31231419169, 36951053089,
  40890770209, 45507433249, 0, 0, 15729124674, 19236672274, 22675038994, 27826606866, 31231419154,
  36951053074, 40890770194, 45507433234, 0, 0, 0, 0, 23784276499, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36951040854, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505253959, 0,
  0, 0, 0, 0, 0, 0, 0, 41460831064, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44898006409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group1_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299639300887, group1_pathWords60, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords60.checked 22299639300887 = true from checked_of_cells (cells := group1_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1453, some w143, some w147, some w2403, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w664,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w1016, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4768, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w4174, none,
  none, none, none, some w4769, some w3269, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w326, none, none, none, none,
  none, some w146, some w21, none, some w583, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w8394, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11086
]
private def group1_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445225714225, 508218087985, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298091905555, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 654285877540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630744097, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 18630744099, 23213998611, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1703387937, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387940
]⟩

private def group1_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299643232919, group1_pathWords61, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group1_pathWords61.checked 22299643232919 = true from checked_of_cells (cells := group1_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1453, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w276, some w3706,
  some w112, none, some w555, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w12755, some w213, some w6095, some w2490, some w12882, some w275, some w5011,
  some w11538, some w283, none, none, some w17, some w3143, some w2489, none, some w289, none, some w11537, none,
  none, none, none, some w18079, none, some w8498, some w3281, some w2297, some w16, some w176, none, none,
  none, none, some w3826, some w2888, some w956, some w3534, some w13154, some w11589, none, none, none, none,
  none, some w12885, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w12961, some w471, some w13156, some w2991, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w13153, some w2680,
  none, none, none, none, none, none, none, none, none, some w13204, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6845, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23922, none, none, some w7281, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24926
]
private def group1_pathWords62 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225714225, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 445225570900,
  508292641060, 0, 663410454820, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040809521, 15729124641, 18630744113, 23213998881, 27820315681, 31768290081, 35340571681,
  41463153441, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 31768290066,
  0, 41463153426, 0, 0, 0, 0, 17807419779, 0, 27826606611,
  32908853779, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23213998884,
  27826598180, 31768290084, 35810586916, 41463153444, 44935164196, 0, 0, 0, 0,
  0, 27826598181, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908710486, 36409779286, 41465090646, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41463128376, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934763401, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1739162401, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1739162404, 0, 0, 2591568164, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2591568470
]⟩

private def group1_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299647427223, group1_pathWords62, 3, [0, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group1_pathWords62.checked 22299647427223 = true from checked_of_cells (cells := group1_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w3428, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w276, some w4195,
  some w112, some w630, some w555, some w67, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w2490, some w7878, some w275, some w1707,
  some w11538, some w141, none, none, some w17, some w3143, some w2489, some w7877, some w289, some w1706, some w11537, some w142,
  none, none, none, none, none, some w8499, some w3281, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, some w8527, some w3534, some w162, some w11589, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w12692, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group1_pathWords63 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225587745, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 445225709860,
  508292641060, 591218946340, 663410454820, 728121028900, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 23213998881, 27826606881, 31768290081, 36951184161,
  41463153441, 45507564321, 0, 0, 15729124674, 18630744114, 23213998866, 27826606866, 31768290066,
  36951184146, 41463153426, 45507564306, 0, 0, 0, 0, 0, 27826607139,
  32908853779, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 32908849444, 35810586916, 40926261540, 44935164196, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2808447777, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2808426788, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group1_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299647427351, group1_pathWords63, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords63.checked 22299647427351 = true from checked_of_cells (cells := group1_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch81 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group1_seed0, group1_seed1, group1_seed2, group1_seed3, group1_seed4, group1_seed5, group1_seed6, group1_seed7, group1_seed8, group1_seed9, group1_seed10, group1_seed11, group1_seed12, group1_seed13, group1_seed14, group1_seed15, group1_seed16, group1_seed17, group1_seed18, group1_seed19, group1_seed20, group1_seed21, group1_seed22, group1_seed23, group1_seed24, group1_seed25, group1_seed26, group1_seed27, group1_seed28, group1_seed29, group1_seed30, group1_seed31, group1_seed32, group1_seed33, group1_seed34, group1_seed35, group1_seed36, group1_seed37, group1_seed38, group1_seed39, group1_seed40, group1_seed41, group1_seed42, group1_seed43, group1_seed44, group1_seed45, group1_seed46, group1_seed47, group1_seed48, group1_seed49, group1_seed50, group1_seed51, group1_seed52, group1_seed53, group1_seed54, group1_seed55, group1_seed56, group1_seed57, group1_seed58, group1_seed59, group1_seed60, group1_seed61, group1_seed62, group1_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group2_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1453, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w276, some w2259,
  some w112, some w97, some w555, some w814, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w26198, some w2490, some w12882, some w275, some w5011,
  some w11538, some w283, none, none, some w17, some w3143, some w2489, none, some w289, none, some w11537, none,
  none, none, none, some w18108, none, some w18299, some w3281, some w1159, some w16, some w2682, none, none,
  none, none, some w3826, some w2888, some w956, some w3534, some w13154, some w11589, none, none, none, none,
  none, some w3397, some w2891, some w284, some w2898, some w2127, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w12692, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14796
]
private def group2_pathWords0 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225714225, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 442939119700,
  508292641060, 591146415700, 663410454820, 728048498260, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18666385969, 23213998881, 27820315681, 31768290081, 35340571681,
  41463153441, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 31768290066,
  0, 41463153426, 0, 0, 0, 0, 18666385939, 0, 27256320531,
  32908853779, 36951184419, 40926265875, 45505475091, 0, 0, 0, 0, 23213998884,
  27826598180, 31768290084, 35810586916, 41463153444, 44935164196, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36946650981, 41465090629, 45503031141, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2808447777, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808447780
]⟩

private def group2_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299647492631, group2_pathWords0, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords0.checked 22299647492631 = true from checked_of_cells (cells := group2_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1857, some w746, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w14996, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, some w4147, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w3405, some w4809, some w474, none, none, none, none,
  none, some w146, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w12591, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9140
]
private def group2_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 588967999060, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27155528241, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181811619,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36409779796, 40930316884, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309448996
]⟩

private def group2_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142357143, group2_pathWords1, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords1.checked 22300142357143 = true from checked_of_cells (cells := group2_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w2178, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w9459, some w746, some w9499, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w4345, some w3162,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w134, some w319, some w4147, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w2544, some w5846, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17587, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group2_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908985905, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582658111060, 654885070420, 719560193620, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 32365631025, 36410119201,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18630611475, 22588918179, 27181811619,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36951175460, 40930322004, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309448484, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group2_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142361111, group2_pathWords2, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords2.checked 22300142361111 = true from checked_of_cells (cells := group2_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w2145, some w820, some w837,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w134, none, some w4147, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w4809, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group2_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27181811505, 31763634737, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40930316884, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group2_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142486167, group2_pathWords3, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords3.checked 22300142486167 = true from checked_of_cells (cells := group2_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, some w59, some w7478, some w388, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w9459, none, some w9499, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7847, some w14, some w2145, some w4345, some w3162,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w11456, some w3067, some w1695,
  none, none, none, some w134, none, some w4147, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w2544, some w4362, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w5868,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w25410, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25380
]
private def group2_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 517983327265, 591215875105, 654885409825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 582658111060, 0, 719560193620, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626349345, 23211909921, 27181811505, 32365631025, 36410119201,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36950992194, 40930338114, 45507372354, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36951175460, 39212185172, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2810782006, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2805355561
]⟩

private def group2_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142490135, group2_pathWords4, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords4.checked 22300142490135 = true from checked_of_cells (cells := group2_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14909, some w202, some w18265, some w281, some w7931,
  some w4810, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w7930, none, some w1348,
  none, none, none, some w134, none, some w1311, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7929, some w583, some w1675, none, none, none, none, none, none,
  some w96, some w15201, some w1708, some w15433, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w11596,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w12574, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491
]
private def group2_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583357729, 22675039009, 27173292321, 32373953569, 36951053089,
  40930333729, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36951053074, 0, 45507433234, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951040309, 40930316869, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36416131926, 40923960150, 44972512086, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2275628065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486
]⟩

private def group2_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142617367, group2_pathWords5, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords5.checked 22300142617367 = true from checked_of_cells (cells := group2_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w147, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1857, some w746, some w135, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w10430, some w126, some w1254,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w3149, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w134, some w3056, some w1311, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3405, some w5846, some w474, none, none, none, none,
  none, some w87, some w21, some w4358, some w583, some w2217, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w2082, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12486, some w4537, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group2_pathWords6 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 588967999060, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 588967998550, 654885069910, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27186991665, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36409779796, 40930322004, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946732869, 40930316869, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417187889, 1699193633, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group2_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142619159, group2_pathWords6, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords6.checked 22300142619159 = true from checked_of_cells (cells := group2_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w202, some w10140, some w820, some w837,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w134, none, some w1311, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w4362, some w2083, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4537, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group2_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 22675039009, 27186669857, 31763634737, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 39212185172, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699193633, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group2_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142748183, group2_pathWords7, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords7.checked 22300142748183 = true from checked_of_cells (cells := group2_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w3700, some w4839, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  some w885, some w1857, some w886, some w907, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w2490, none, some w2334, some w5011,
  some w79, some w283, none, none, some w17, some w3143, some w2489, none, none, none, some w267, none,
  none, none, none, some w134, some w11291, some w18272, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, some w12963, some w3405, some w15359, some w13208, none, none, none, none,
  none, some w3397, some w2891, some w6133, some w2898, some w1851, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7281, some w17861,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12688
]
private def group2_pathWords8 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 361422821425, 434909116465, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  526539368020, 588967999060, 663441450580, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23213998881, 0, 31763634225, 35340571681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588926339, 27181819779,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 32908715604, 36409779796, 41465095764, 44966159956, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36810499941, 41465090629, 45400426341, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2591568164, 2810390100, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808222601
]⟩

private def group2_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300150745623, group2_pathWords8, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords8.checked 22300150745623 = true from checked_of_cells (cells := group2_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w4839, none, some w107, some w38, some w750, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w1857, none, some w907, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w1112, some w180, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w2490, some w2145, some w2334, some w5011,
  some w1482, some w283, none, none, some w17, some w3143, some w2489, none, none, some w246, some w267, some w2221,
  none, none, none, some w134, none, some w18272, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w2294, some w1849, some w2083, none, none, none, none,
  none, some w3397, some w2891, some w2448, some w2898, some w189, none, none, none, none, none, none,
  some w3837, some w471, some w181, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group2_pathWords9 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434909116465, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 588967999060, 0, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 591215535190, 663441450070, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23213998881, 27181811505, 31763634225, 35340571681,
  40860275745, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 0, 27181819779,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36810487380, 39212054100, 45400421972, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36950970949, 41465090629, 45507351109, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 40922850390, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group2_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300150874647, group2_pathWords9, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords9.checked 22300150874647 = true from checked_of_cells (cells := group2_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1243, none, some w147, some w38, some w11, none, none,
  none, some w313, none, some w1242, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, some w1857, none, some w907, none, none, none, none, none, some w175, none, some w127,
  none, some w568, none, none, none, none, none, none, some w179, some w10430, some w180, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w10128, some w3149, some w2334, some w5011,
  some w79, some w283, none, none, some w17, some w3143, some w10127, some w12853, none, none, some w267, none,
  none, none, none, some w134, none, some w1311, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, some w5271, some w1849, some w2900, none, none, none, none,
  none, some w3397, some w2891, some w15207, some w2898, some w7425, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11204
]
private def group2_pathWords10 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 434993988385, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 434993988370, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 588967999060, 0, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 526539367510, 588967998550, 663441450070, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22677127969, 27186991665, 31763634225, 35340571681,
  40926265905, 43896951841, 0, 0, 15729124674, 18630744114, 22677127954, 27187124274, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 36813043284, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36810499909, 41465090629, 45400426309, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806125449
]⟩

private def group2_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300151005719, group2_pathWords10, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords10.checked 22300151005719 = true from checked_of_cells (cells := group2_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w4195,
  some w112, some w630, some w1016, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18008, some w12772, some w14909, some w14, some w7878, some w275, some w1707,
  some w4001, some w141, none, none, some w17, some w51, some w15, some w7877, some w289, some w1706, some w4174, some w142,
  none, none, none, some w134, none, some w12859, some w3281, some w12974, some w16, some w13206, none, none,
  none, none, some w73, some w4148, some w8527, some w3534, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w96, some w15201, some w1068, some w15433, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w18793, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w17859, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5227
]
private def group2_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445225709860,
  508292641060, 591218946340, 654285877540, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11145738801, 15693351201, 18583357729, 23211909921, 27826606881, 31768290081, 36951184161,
  40892867361, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27826606866, 31768290066,
  36951184146, 40892867346, 45507564306, 0, 0, 0, 18630611475, 0, 27254231571,
  32908853779, 35810611731, 40926265875, 44935189011, 0, 0, 0, 0, 23211909924,
  27254206756, 32908849444, 35810586916, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36416131926, 40930321494, 44972512086, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 39212185176, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808449313, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group2_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300175909655, group2_pathWords11, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords11.checked 22300175909655 = true from checked_of_cells (cells := group2_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1453, some w1543, some w147, some w6568, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w1824,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w10404,
  some w112, some w1857, some w1016, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18008, some w12772, some w12797, some w14, some w7879, some w275, some w837,
  some w4001, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w4174, none,
  none, none, none, some w134, some w12841, some w12859, some w3281, some w12974, some w16, some w13206, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w474, none, none, none, none,
  none, some w87, some w21, some w6133, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w18793, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w17859, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17860
]
private def group2_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 445225714225, 507415927345, 591218950705, 654246836785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298662191635, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445117536340,
  508292641060, 588967999060, 654285877540, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11145738801, 15693351201, 18666386977, 23211909921, 27826607137, 31768290081, 36951184417,
  40892867361, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 40892867346, 0, 0, 0, 0, 18630611475, 23784284691, 27254231571,
  32908853779, 35810611731, 40926265875, 44935189011, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499941, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 39212185176, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2808449313, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808449316
]⟩

private def group2_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300175911447, group2_pathWords12, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords12.checked 22300175911447 = true from checked_of_cells (cells := group2_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w147, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w10404,
  some w112, some w1857, some w1016, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w10430, some w126, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w25871, some w26065, some w12801, some w202, some w7879, some w2254, some w837,
  some w18864, some w41, none, none, some w17, some w3969, some w203, some w4996, some w2253, none, some w18863, none,
  none, none, none, some w9208, some w18229, some w10148, some w3281, some w27586, some w16, some w29591, none, none,
  none, none, some w73, some w4148, some w956, some w3534, some w7395, some w474, none, none, none, none,
  none, some w87, some w21, some w15207, some w583, some w2217, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w13168, none, none, none, none, none, none, none, none, some w28273, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11086, none, none, none, some w17860,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14798
]
private def group2_pathWords13 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 445117536340,
  508292641060, 588967999060, 654285877540, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 588967998550, 654885069910, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11145607729, 15691254049, 19165385265, 22675039009, 27826607137, 31231419169, 36951184417,
  40890770209, 45507564577, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 40890770194, 0, 0, 0, 0, 19165385235, 23784276499, 27721765395,
  32908853779, 35777057299, 40926265875, 44901634579, 0, 0, 0, 0, 23211909924,
  27254206756, 31768290084, 35810586916, 40892867364, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810499909, 40930316869, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477639, 0,
  0, 0, 0, 0, 0, 0, 0, 39212184664, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703387940, 0, 0, 0, 2808449316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2810782806
]⟩

private def group2_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300176171543, group2_pathWords13, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords13.checked 22300176171543 = true from checked_of_cells (cells := group2_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w1453, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w276, some w19510,
  some w112, some w1857, some w555, some w907, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, none, some w180, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w18012, some w12772, some w291, some w2490, some w12882, some w275, some w5011,
  some w11538, some w283, none, none, some w17, some w3143, some w2489, none, some w289, none, some w11537, none,
  none, none, none, some w134, none, some w12859, some w3281, some w12974, some w16, some w13206, none, none,
  none, none, some w3826, some w2888, some w956, some w3534, some w13154, some w11589, none, none, none, none,
  none, some w3397, some w2891, some w6133, some w2898, some w1851, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w19179, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w12692, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14796
]
private def group2_pathWords14 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445225714225, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 445219158100,
  508292641060, 588967999060, 663410454820, 726406821460, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 0, 663441450070, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11181381681, 15693351201, 18630611505, 23213998881, 27820315681, 31768290081, 35340571681,
  41463153441, 43896951841, 0, 0, 15729124674, 18630744114, 23213998866, 0, 31768290066,
  0, 41463153426, 0, 0, 0, 0, 18630611475, 0, 27254231571,
  32908853779, 35810611731, 40926265875, 44935189011, 0, 0, 0, 0, 23213998884,
  27826598180, 31768290084, 35810586916, 41463153444, 44935164196, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36810499941, 41465090629, 45400426341, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44935164201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2808447777, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808447780
]⟩

private def group2_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300184298007, group2_pathWords14, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords14.checked 22300184298007 = true from checked_of_cells (cells := group2_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w121, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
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
private def group2_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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

private def group2_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679226135, group2_pathWords15, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords15.checked 22300679226135 = true from checked_of_cells (cells := group2_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, some w15641, none, some w579, none, none, none, none,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w7479, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13379, some w978, some w13474,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w2252, none, some w1707,
  none, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w1706, some w11490, some w142,
  none, none, none, none, none, none, none, some w1744, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w10253, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, some w15202, some w1726, some w15435, none, none, none, none, none, none,
  some w832, some w1551, some w4606, some w15434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w15427, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, some w1165, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7800, some w1141, none, none, none, none, none, none, none, none,
  none, some w17857
]
private def group2_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 589391352850,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591218946580, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582659216470, 654885131350, 719561299030, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27793175873, 0, 36951184161,
  0, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36951184146, 40930333714, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36951184148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36416201029, 40930320709, 44972581189, 0, 0, 0,
  0, 0, 0, 32366531670, 36409840726, 40930317398, 44972577878, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 2586973270, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808430905
]⟩

private def group2_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679226127, group2_pathWords16, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords16.checked 22300679226127 = true from checked_of_cells (cells := group2_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w19661, some w746, some w19911, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, none, some w7917, none, some w456,
  none, none, none, none, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w3405, some w5846, some w29634, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24334, some w12622, some w25416, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group2_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582659155540, 654885070420, 719561238100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36409779796, 40930322004, 44972582484, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2276012326, 2558144806, 2810786086, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group2_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679227927, group2_pathWords17, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords17.checked 22300679227927 = true from checked_of_cells (cells := group2_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w31494, some w388, some w32736, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w3162,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, some w254, some w27867, some w3067, some w29635,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w191, some w21, some w5831, some w160, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5495, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582659494945, 654885409825,
  719561577505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36410119201,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36416218434, 40930338114, 44972598594, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40926122565, 44972577349, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309448481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679229975, group2_pathWords18, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords18.checked 22300679229975 = true from checked_of_cells (cells := group2_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w5617, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w31493,
  some w2840, some w32735, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, some w5831, some w583, some w5866, none, none, none, none, none, none,
  none, some w27865, some w4175, some w29632, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w4547, some w25417, none, none,
  none, none, none, none, none, some w11124, some w14701, some w25418, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11142, some w2589, none, none, none, none, none, none, none, none,
  none, some w25389
]
private def group2_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582659155045, 654885069925, 719561237605, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 36416197189, 40930316869, 44972577349, 0, 0, 0,
  0, 0, 0, 0, 36416197190, 40930316870, 44972577350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2558145093, 2810786373, 0, 0,
  0, 0, 0, 0, 0, 2275611206, 2558145094, 2810786374, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448440,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808357177
]⟩

private def group2_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679234071, group2_pathWords19, 2, [4, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords19.checked 22300679234071 = true from checked_of_cells (cells := group2_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, none, some w7917, none, some w456,
  none, none, none, none, none, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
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
private def group2_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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

private def group2_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679291415, group2_pathWords20, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords20.checked 22300679291415 = true from checked_of_cells (cells := group2_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w5617, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w15641, none, some w579, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13379, some w978, some w13474,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, none, none, none, none, some w837,
  none, some w41, none, none, some w613, none, none, none, none, some w1903, none, some w88,
  none, none, none, none, none, none, none, some w1744, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, some w2654, none,
  none, none, none, some w751, none, some w6423, none, none, some w5763, none, none, none,
  none, some w894, none, some w12691, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group2_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 589391352850,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582659216470, 654885131350, 719561299030, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 0, 0, 0, 0, 36951184417,
  0, 45507564577, 0, 0, 15442793490, 0, 0, 0, 0,
  36951184402, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951184403, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 980833313, 0, 0, 0, 0,
  2271560241, 0, 2808431153, 0, 0, 980833298, 0, 0, 0,
  0, 2271559986, 0, 2808430898, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group2_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679225887, group2_pathWords21, 2, [0, 1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords21.checked 22300679225887 = true from checked_of_cells (cells := group2_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, none, some w837,
  some w80, some w41, none, none, some w17, some w121, some w15, none, none, some w3283, some w85, some w204,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, some w4528, none, none,
  none, none, none, some w250, none, some w2663, none, none, none, none, none, none,
  none, some w1021, none, some w6876, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 0, 36951184417,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36951184434, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609647153, 0, 0, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 2271560466, 0, 2808431378, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679225911, group2_pathWords22, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords22.checked 22300679225911 = true from checked_of_cells (cells := group2_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, none, some w7917, none, some w456,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w27940, some w4809, some w2218, none, none, none, none,
  none, some w146, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w159, some w27866, some w2125, some w29633, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8417, some w11158, some w25419, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w25393
]
private def group2_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36836959524, 40930316884, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
  0, 0, 0, 32373936726, 36416197206, 40930316886, 44972577366, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611222, 2558145110, 2810786390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808422713
]⟩

private def group2_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679226007, group2_pathWords23, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords23.checked 22300679226007 = true from checked_of_cells (cells := group2_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w5617, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w203, some w1232, none, some w7917, none, some w456,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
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
  none, none, some w1867, some w2435, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group2_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2838570104, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group2_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679488023, group2_pathWords24, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords24.checked 22300679488023 = true from checked_of_cells (cells := group2_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, some w303, none, some w7917, none, some w456,
  none, none, none, none, none, none, none, some w3846, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7799, some w2018, none, none, none, none, none, none, none, none,
  none, some w25383
]
private def group2_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36951114259, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2467448184,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2807308601
]⟩

private def group2_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679750167, group2_pathWords25, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords25.checked 22300679750167 = true from checked_of_cells (cells := group2_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, none, none, some w5617, some w38, some w847, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, none, none, none, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w5079, some w180, some w5096,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, some w89, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2490, none, none, some w5011,
  some w1298, some w283, none, none, some w17, some w121, some w2489, none, none, some w7917, some w267, some w1852,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w2888, none, none, none, none, none, none, none, none,
  none, some w191, some w2891, some w5831, some w2898, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w6423, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w25396, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group2_pathWords26 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 0, 0, 589391352865, 662372242465,
  726796751905, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 582659155030, 663441450070, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23213998881, 0, 0, 35340571681,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23213998866, 0, 0,
  36836959554, 41398265154, 45424796994, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32908710469, 36416197189, 41465090629, 44972577349, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2808431153, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2808431160, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group2_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300687614487, group2_pathWords26, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords26.checked 22300687614487 = true from checked_of_cells (cells := group2_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30755, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w218, none, some w28, none, some w0, none, none, none, none, some w7, some w30618,
  some w112, some w31287, some w1016, some w32730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4148, none, some w3534, some w7395, some w29611, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w471, some w1068, some w6179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, some w17534, some w2433, some w17862,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group2_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 445126300705, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 445225714195, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436067709220,
  508292641060, 572969791780, 654285877540, 718963028260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27254206756, 0, 35810586916, 40892867364, 44935189284, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 2276012324, 2558144804, 2810786084, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group2_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300712780311, group2_pathWords27, 2, [3, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords27.checked 22300712780311 = true from checked_of_cells (cells := group2_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w820, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, none, some w7917, none, some w456,
  none, none, none, some w134, none, some w4147, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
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
private def group2_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31763634737, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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

private def group2_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301216096791, group2_pathWords28, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords28.checked 22301216096791 = true from checked_of_cells (cells := group2_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w2776, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w19662, some w126, some w19912,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w4331, some w3154, some w320, some w18652,
  some w4171, some w19189, none, none, some w17, some w2879, some w4566, some w3271, some w328, some w18651, some w4363, some w19188,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, some w18649, some w583, some w19186, none, none, none, none, none, none,
  some w3835, some w18650, some w1068, some w19187, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w19175, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14648, none, some w8451, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582660264790, 654885069910, 719562347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 22708462369, 27792790305, 31764095777, 36416279329,
  39819125537, 44972659489, 0, 0, 15729124674, 19737760530, 22708462354, 27792790290, 31764095762,
  36416279314, 39819125522, 44972659474, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 36416266549, 40930316869, 44972646709, 0, 0, 0,
  0, 0, 0, 32367579990, 36416267094, 40930321494, 44972647254, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934828617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2302808918, 0, 2839679830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301752967959, group2_pathWords29, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords29.checked 22301752967959 = true from checked_of_cells (cells := group2_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w976, none, some w76, none, some w13, none, none,
  none, some w2, none, some w975, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1790, some w320, some w1765,
  some w80, some w1772, none, none, some w17, some w51, some w1174, some w1762, some w328, some w1743, some w85, some w1748,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w96, some w471, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w5210, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group2_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435025322785, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 435025322770, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27189080865, 31764095777, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 18630613554, 23211885330, 27189080850, 31764095762,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1737048865, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group2_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301753098807, group2_pathWords30, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords30.checked 22301753098807 = true from checked_of_cells (cells := group2_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w5318, some w976, some w59, some w1211, some w388, some w1214, none, none,
  none, some w2, none, some w975, none, some w1210, none, some w1213, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w1790, some w1444, some w1765,
  some w4171, some w1772, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w4363, some w1748,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2448, some w160, some w189, none, none, none, none, none, none,
  some w96, some w27869, some w181, some w29637, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, some w8423, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w25423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25385
]
private def group2_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370348168225, 435025322785, 517983327265, 582660481825, 654885409825,
  719562564385, 0, 0, 0, 298089816850, 0, 435025322770, 0, 582660481810,
  0, 719562564370, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708445985, 27189080865, 32367797025, 36848431905,
  39819125537, 45438366497, 0, 0, 15729124674, 18630613554, 22708445970, 27189080850, 32367797010,
  36848431890, 39819125522, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950970949, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36416266550, 40922850390, 44972646710, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 2488693537, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2810790454, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808287817
]⟩

private def group2_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301753102871, group2_pathWords31, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords31.checked 22301753102871 = true from checked_of_cells (cells := group2_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, some w1437, some w776, none, some w1134, some w38, some w616, none, none,
  none, some w313, none, some w775, none, some w1133, none, some w615, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, none,
  none, none, none, none, none, none, none, none, none, some w175, none, some w1858,
  none, some w1331, none, none, none, none, none, none, some w179, some w1112, some w180, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6095, some w26423, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w3143, some w26422, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w3826, some w2888, none, none, none, none, none, none, none, none,
  none, some w3397, some w2891, some w2448, some w2898, some w189, none, none, none, none, none, none,
  some w3837, some w471, some w181, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w5865, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9108, none, none, some w8423, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25403
]
private def group2_pathWords32 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 371417715745, 435027411745, 0, 589574939425, 662372242465,
  727013884705, 0, 0, 0, 298091905810, 0, 435027411730, 0, 589574939410,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  445225570885, 0, 589519103845, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 526539367510, 591215535190, 663441450070, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630744113, 22710551329, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630744114, 22710551314, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23213998884,
  27826598180, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 36950970949, 41465090629, 45507351109, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 40922850390, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934898569, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699316513, 0,
  0, 2488693537, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2810384969
]⟩

private def group2_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22301761487383, group2_pathWords32, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords32.checked 22301761487383 = true from checked_of_cells (cells := group2_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w4832, some w2686, some w3, none, some w976, none, some w1134, none, some w19913, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w2696, none, some w2705, none, none, none, none, some w19402, none,
  some w72, some w1857, some w746, some w135, none, none, none, none, none, some w19446, none, some w931,
  none, some w1458, none, none, none, none, none, none, none, some w15639, none, none,
  none, none, none, none, none, none, none, some w19666, none, some w1278, none, none,
  none, none, none, none, none, none, some w19730, some w1381, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14871, some w14888, some w291, some w4331, some w10143, some w320, some w27870,
  some w4171, some w19190, none, none, some w18065, some w51, some w4566, some w7864, some w328, some w10226, some w4363, none,
  none, none, none, some w134, some w6895, none, some w3279, some w1574, none, some w15430, none, none,
  none, none, some w26489, some w18253, some w582, some w3405, some w5846, some w474, none, none, none, none,
  none, some w26932, some w27156, some w15197, some w28614, some w7976, none, none, none, none, none, none,
  some w27472, some w27852, none, none, none, none, none, none, none, none, none, some w27948,
  some w18821, some w2346, none, none, none, none, none, none, none, none, some w28341, some w13182,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5777, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14641
]
private def group2_pathWords33 : PathTable 10 := ⟨#[
  0, 164628036145, 251131090465, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  719562564145, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  582660481555, 0, 719562564115, 0, 0, 0, 0, 369924667540, 0,
  517982987860, 588967999060, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  421236541765, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 0, 582556488790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 589574575015, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 637100178040, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629937, 15693334817, 18630611505, 22708462369, 27189082673, 31764095777, 36416280097,
  39819125537, 44972660257, 0, 0, 15695693154, 18630613554, 22708462354, 27189082674, 31764095762,
  36848433714, 39819125522, 0, 0, 0, 0, 18630611475, 22708445715, 0,
  32367796755, 36344992275, 0, 44934926867, 0, 0, 0, 0, 23213576852,
  26327283860, 32373941844, 36409779796, 40930322004, 43798525524, 0, 0, 0, 0,
  0, 27819845957, 31710226757, 36409780549, 40930316901, 43795319109, 0, 0, 0,
  0, 0, 0, 32800674902, 36409873494, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36848411559, 39818761127, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 39818771064, 43798255224,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271562017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275616340
]⟩

private def group2_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302289840647, group2_pathWords33, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords33.checked 22302289840647 = true from checked_of_cells (cells := group2_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w11, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w15639, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14871, some w14888, some w291, some w4331, some w10143, some w320, some w837,
  some w4171, some w41, none, none, some w17, some w51, some w4566, some w7864, some w328, some w10226, some w4363, none,
  none, none, none, some w134, some w280, some w4147, none, some w1574, some w16, some w15430, none, none,
  none, none, some w73, some w22, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w87, some w21, some w15197, some w583, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5777, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group2_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582556488790, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629937, 15693334817, 18630611505, 22708462369, 27189082673, 31764095777, 36951184417,
  39819125537, 45507564577, 0, 0, 15729124674, 18630613554, 22708462354, 27189082674, 31764095762,
  36848433714, 39819125522, 0, 0, 0, 0, 18630611475, 23211885075, 27181811619,
  0, 36344992275, 40926265875, 44934926867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36409780549, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2271562017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group2_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302289838615, group2_pathWords34, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords34.checked 22302289838615 = true from checked_of_cells (cells := group2_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w976, none, some w1134, none, some w117, none, none,
  none, some w2, none, some w975, none, some w1133, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w1858,
  none, some w178, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w4331, some w10143, some w320, some w1323,
  some w4171, some w15432, none, none, some w17, some w121, some w4566, some w7864, some w328, some w1333, some w4363, some w15431,
  none, none, none, none, some w280, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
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
private def group2_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435025322785, 0, 589574939425, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 435025322770, 0, 589574939410,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 589519103845, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22708462369, 27189082673, 31764095777, 36344992545,
  39819125537, 44934927137, 0, 0, 15729124674, 18630611730, 22708462354, 27189082674, 31764095762,
  36344992530, 39819125522, 44934927122, 0, 0, 0, 0, 23211885075, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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

private def group2_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22302826709527, group2_pathWords35, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords35.checked 22302826709527 = true from checked_of_cells (cells := group2_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w19479, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5515, some w5233, some w4138, some w14, some w1025, some w3398, some w13006,
  some w80, some w13211, none, none, some w17, some w4328, some w15, some w1043, none, some w13005, some w85, some w13210,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w5528, some w22, some w622, some w5556, some w4800, none, none, none, none, none,
  none, some w87, some w21, none, some w583, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w24404, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group2_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 436349842465, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757555249, 15695696929, 18681930529, 23211909921, 27792851745, 31769375777, 36416340769,
  40926266145, 44972720929, 0, 0, 15729124674, 18681930514, 23211909906, 27792851730, 0,
  36416340754, 40926266130, 44972720914, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24032981284,
  27793174820, 31769375012, 36866335524, 40105554212, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304145972, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group2_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900451383, group2_pathWords36, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group2_pathWords36.checked 22303900451383 = true from checked_of_cells (cells := group2_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w1028, none, some w50, none, none, none, none,
  none, some w458, none, some w1135, none, some w56, none, none, none, none, some w27, some w11669,
  none, some w11711, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w5622, some w978, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17968, some w130, some w4138, some w14, some w4149, none, some w4596,
  some w1299, some w8606, none, none, some w12773, some w4328, some w15, some w4571, none, some w4793, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w1744, some w123, some w93, none, none,
  none, none, some w12842, some w82, some w1332, some w6137, some w15275, some w6183, none, none, none, none,
  none, some w239, some w86, some w7381, some w1726, some w929, none, none, none, none, none, none,
  some w232, some w1551, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, some w14652, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group2_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436349841940,
  0, 589861368340, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591214613590, 654885131350, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9570915649, 15729124673, 18681930529, 23211909921, 27271865121, 0, 36866335521,
  41391973697, 43796436289, 0, 0, 15695696914, 18681930514, 23211909906, 27271865106, 0,
  36866335506, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 24032981524,
  27793175060, 31769375252, 36866302740, 40105554452, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36950913349, 40930320709, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36409840726, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 2304143892, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group2_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303900516879, group2_pathWords37, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords37.checked 22303900516879 = true from checked_of_cells (cells := group2_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w753, some w1, some w314, none, some w19509, none, some w147, some w38, some w11, none, none,
  none, some w313, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w276, some w19481,
  none, some w3084, none, some w2056, none, none, none, none, none, some w175, none, none,
  none, none, none, none, none, none, none, none, some w179, some w4413, some w180, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w144, none, none, none, none, none,
  none, none, none, none, none, some w425, none, none, none, none, none, none,
  none, none, none, none, none, some w17976, some w5233, some w18114, some w2490, some w18306, some w18534, some w4596,
  some w79, some w2302, none, none, some w17, some w18113, some w2489, some w18305, none, some w4793, some w267, some w2397,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w18238, some w2888, some w3532, some w5556, some w3285, some w4624, none, none, none, none,
  none, some w3397, some w2891, none, some w2898, none, none, none, none, none, none, none,
  some w3837, some w471, some w4617, some w2991, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w3852, some w2680,
  none, none, none, none, none, none, none, none, none, some w19181, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6845, none, none, some w10026, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w7823, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25405
]
private def group2_pathWords38 : PathTable 10 := ⟨#[
  0, 156069697585, 251665994785, 298091905825, 0, 445125317665, 0, 591218950705, 662372242465,
  728121033265, 0, 0, 0, 298091905810, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371423981860, 436383265060,
  0, 589861368100, 0, 727300190500, 0, 0, 0, 0, 0,
  445225570885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 526539367510, 589821983350, 663441450070, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 663410188600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958367625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757685809, 15695696929, 18684019489, 23213998881, 27273954081, 32808457249, 36866335521,
  40926265905, 45456261921, 0, 0, 15729124674, 18684019474, 23213998866, 27273954066, 0,
  36866335506, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 24066404644,
  27826598180, 31769243940, 36866335524, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27826598469, 32908710469, 0, 41465090629, 0, 0, 0, 0,
  0, 0, 0, 32908715094, 36409779286, 41465095254, 44966159446, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136824, 44934897976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44966159449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1739162401, 0,
  0, 2506588961, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2810389590, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2810389593
]⟩

private def group2_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22303908839959, group2_pathWords38, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords38.checked 22303908839959 = true from checked_of_cells (cells := group2_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4149, none, some w4596,
  some w7390, some w41, none, none, some w17, some w121, some w15, some w4571, none, some w4793, none, some w456,
  none, none, none, none, none, some w368, none, some w5270, some w16, some w5296, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w4800, some w29612, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27271865121, 0, 36866335521,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27271865106, 0,
  36866335506, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  0, 36416340499, 40926265875, 44972720659, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 40105554212, 44935229732, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22304974193175, group2_pathWords39, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords39.checked 22304974193175 = true from checked_of_cells (cells := group2_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w1605, some w2260, none, some w76, none, some w13, none, none,
  none, some w625, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w630, none, some w67, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12790, some w3148, some w15059, some w902, some w1707,
  some w80, some w141, none, none, some w17, some w5799, some w3147, some w18384, some w917, some w1706, some w85, some w142,
  none, none, none, none, none, none, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w1792, some w4597, some w162, some w365, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12502, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w1476, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group2_pathWords40 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 371925333025, 453247194145, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298123240210, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632702513, 23245333281, 28327949345, 32369885985, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18632702514, 23245333266, 28327949634, 32369885970,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32369881380, 36884328740, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1450849313, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group2_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195418935, group2_pathWords40, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords40.checked 22308195418935 = true from checked_of_cells (cells := group2_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5601, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, some w2833,
  some w72, some w3876, some w746, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14864, some w213, some w18081, some w3148, none, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w5799, some w3147, none, none, none, none, none,
  none, none, none, some w26159, some w11292, none, some w297, some w2297, some w16, some w176, none, none,
  none, none, some w6452, some w4338, some w5543, some w4597, some w18839, none, none, none, none, none,
  none, some w15058, some w532, some w15214, some w4801, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12480, none, none, some w10020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w11131, none, none,
  none, none, none, none, none, none, none, some w24419
]
private def group2_pathWords41 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361424779825, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 453247177300,
  517982987860, 590149259860, 654885070420, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10042767921, 15729124641, 17827396145, 23245333281, 0, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 18562516899, 22589048739, 0,
  32369885715, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23245333284,
  28327948580, 31837065812, 36884328740, 40393445972, 0, 0, 0, 0, 0,
  0, 28327948581, 31837065797, 36884328741, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1411807793, 0, 0,
  2305270561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2305270564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2305270565
]⟩

private def group2_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195420823, group2_pathWords41, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords41.checked 22308195420823 = true from checked_of_cells (cells := group2_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5601, some w2260, none, some w2311, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  some w72, some w630, some w746, some w67, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18081, some w3148, none, some w4343, some w1707,
  some w28417, some w141, none, none, some w17, some w5799, some w3147, some w18384, none, some w1706, none, some w142,
  none, none, none, none, some w11292, none, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w1792, some w4597, some w162, some w365, none, none, none, none,
  none, some w7332, some w532, some w7382, some w4801, some w919, none, none, none, none, none, none,
  some w1283, some w471, some w11491, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w11581, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12480, none, none, some w10020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w1476, none, none,
  none, none, none, none, none, none, none, some w24496
]
private def group2_pathWords42 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361424779825, 453247194145, 0, 590149276705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  517982987860, 591218946340, 654885070420, 728121028900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17827396145, 23245333281, 0, 31837082657, 36951184161,
  40393462817, 45507564321, 0, 0, 15729124674, 18632702514, 23245333266, 28327949634, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 0, 22589048739, 0,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32369881380, 36884328740, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36951171381, 40393445957, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36409779286, 40930333734, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843217799, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1411807793, 0, 0,
  2305270561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309448245
]⟩

private def group2_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195420951, group2_pathWords42, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords42.checked 22308195420951 = true from checked_of_cells (cells := group2_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w11642, none, none, some w76, none, some w13, none, none,
  none, some w625, some w11641, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, none, none, none, none, none, none, none, none, some w233, some w211, some w214,
  some w2840, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25791, some w599, some w18133, some w3148, some w15059, some w902, some w7385,
  some w80, some w1275, none, none, some w17, some w18132, some w3147, none, some w917, some w7384, some w85, some w1349,
  none, none, none, none, none, none, some w297, some w5561, some w16, some w445, none, none,
  none, none, some w6452, some w4338, none, some w4597, none, none, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, none, none, none, none, none, none, none,
  some w321, some w471, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5767, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group2_pathWords43 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 362547749665, 0, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298123240210, 362547749650, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 517982987365, 590149259845, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9774332465, 15729124385, 18950365985, 23245333281, 28327949345, 32369885985, 36951180065,
  40926266145, 45507560225, 0, 0, 15729124674, 18950365970, 23245333266, 0, 32369885970,
  36951180050, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  32369885715, 36951179795, 40926265875, 45507559955, 0, 0, 0, 0, 23245333284,
  28327948580, 0, 36884328740, 0, 0, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36409779286, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416078113, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group2_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195426871, group2_pathWords43, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords43.checked 22308195426871 = true from checked_of_cells (cells := group2_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5601, some w182, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  some w72, some w97, some w746, some w2007, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4137, some w3148, none, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w5799, some w3147, none, none, none, none, none,
  none, none, none, some w2743, some w11292, some w277, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w582, some w4597, some w5846, some w4619, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, some w5858, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w17326, none, none, some w10020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w11131, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group2_pathWords44 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361424779825, 434906896945, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  517982987860, 591146415700, 654885070420, 700389561940, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700465, 23245333281, 0, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22589048739, 27181681059,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32373941844, 36884328740, 40930322004, 43796436564, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1452831281, 0, 0,
  2305270561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2305270564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group2_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195486231, group2_pathWords44, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords44.checked 22308195486231 = true from checked_of_cells (cells := group2_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, some w84, none, some w2262, none, some w8747, none, none,
  none, some w625, none, some w83, none, some w2261, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w630, none, some w67, none, none, none, none, none, some w233, none, some w214,
  none, some w1544, none, none, none, none, none, none, some w5, some w5624, some w126, some w700,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w6228, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, some w9201, some w9214, some w3148, some w9243, some w3157, some w8547,
  some w18835, some w8626, none, none, some w17, some w9213, some w3147, some w9242, some w3156, some w8546, some w18834, some w8625,
  none, none, none, none, some w2970, none, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w1792, some w4597, some w162, some w365, none, none, none, none,
  none, some w9241, some w532, some w8545, some w4801, some w8624, none, none, none, none, none, none,
  some w96, some w11457, some w1708, some w2551, none, none, none, none, none, none, none, some w9306,
  some w35, some w9398, none, none, none, none, none, none, none, none, some w10261, some w13230,
  none, none, none, none, none, none, none, none, none, some w29588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w427, none, none, none, none, none, none, none, none,
  none, some w25382
]
private def group2_pathWords45 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 434991899425, 0, 590109713185, 0,
  701532501025, 0, 0, 0, 298123240210, 0, 434991899410, 0, 590109713170,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 591216644950, 654885069910, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 14337733665, 19202986785, 23245333281, 28327564065, 31229322017, 36883944225,
  40353899297, 45473878817, 0, 0, 15729124674, 19202986770, 23245333266, 28327564050, 31229322002,
  36883944210, 40353899282, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32369881380, 36884328740, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327551285, 31837065797, 36883931445, 40393445957, 45473866037, 0, 0, 0,
  0, 0, 0, 32373941334, 36951040854, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390589287, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45471704184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44898006377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2806134121
]⟩

private def group2_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308195681047, group2_pathWords45, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords45.checked 22308195681047 = true from checked_of_cells (cells := group2_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5602, none, some w2308, some w147, some w2403, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, some w1123,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, some w2833,
  some w3563, some w3876, some w62, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14864, some w213, some w26179, some w3148, some w5250, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w5799, some w3147, none, none, none, none, none,
  none, none, none, some w26180, some w26507, none, some w297, some w2297, some w16, some w176, none, none,
  none, none, some w6452, some w4338, some w5543, some w4597, some w18839, some w326, none, none, none, none,
  none, some w15058, some w532, some w15214, some w4801, none, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24617
]
private def group2_pathWords46 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361458203185, 0, 516005730865, 591218950705, 653444676145,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298125328915, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 453247177300,
  524810753620, 590149259860, 662249698900, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10042767921, 15729124641, 18632833057, 23245333281, 27181742641, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 18632833059, 23247421971, 0,
  32369885715, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23245333284,
  28327948580, 31837065812, 36884328740, 40393445972, 43774408276, 0, 0, 0, 0,
  0, 28327948581, 31837065797, 36884328741, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524590372
]⟩

private def group2_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308199613079, group2_pathWords46, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords46.checked 22308199613079 = true from checked_of_cells (cells := group2_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w2178, some w1558, some w147, some w13412, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w11740, none, none, none, none, some w30210,
  some w1252, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w401, some w31492, some w6213, some w32734, none, none, none, none, none, some w4, none, some w11727,
  none, some w1177, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w820, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w13002, none, none,
  none, none, none, some w134, some w6893, some w4147, some w7352, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4153, some w13058, some w18908, some w1506, none, none, none, none,
  none, some w87, some w21, some w13057, some w583, some w1676, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w14794
]
private def group2_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434908985905, 517983061345, 591218950705, 654885143905,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  654885086530, 0, 0, 0, 0, 297982855075, 361337686435, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 582658233940, 654885131860, 719560316500, 0, 0, 0, 0, 0,
  444690797125, 0, 591218684485, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36409795906, 0, 0, 0, 0, 0, 18630611475, 22592124435, 27181811619,
  32365630995, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365549140, 36951167780, 40930317908, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951167557, 40930316869, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2808164933
]⟩

private def group2_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142355991, group2_pathWords47, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords47.checked 22300142355991 = true from checked_of_cells (cells := group2_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, some w5601, some w2178, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  some w72, some w1857, some w746, some w135, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w3148, none, some w1297, some w837,
  some w79, some w41, none, none, some w17, some w5799, some w3147, none, none, none, none, none,
  none, none, none, some w134, some w11292, some w4147, some w297, some w1159, some w16, some w92, none, none,
  none, none, some w6452, some w4338, some w582, some w4597, some w5846, some w474, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, some w588, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w4117, none, none, some w10020, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w11131, none, none,
  none, none, none, none, none, none, none, some w2660
]
private def group2_pathWords48 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 361424779825, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  517982987860, 588967999060, 654885070420, 700391650900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23245333281, 0, 32369885745, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22589048739, 27181811619,
  32369885715, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23245333284,
  28327948580, 32373941844, 36884328740, 40930322004, 43798525524, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1450742321, 0, 0,
  2305270561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2305270564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205
]⟩

private def group2_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308732291607, group2_pathWords48, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords48.checked 22308732291607 = true from checked_of_cells (cells := group2_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, some w84, none, some w2262, none, some w11, none, none,
  none, some w625, none, some w83, none, some w2261, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w233, none, some w214,
  none, some w1544, none, none, none, none, none, none, some w5, some w10430, some w126, some w1254,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w8082, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25867, some w26064, some w291, some w3148, some w3149, some w3157, some w837,
  some w18835, some w41, none, none, some w17, some w5799, some w3147, some w692, some w3156, some w27988, some w18834, none,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w29590, none, none,
  none, none, some w6452, some w4338, some w15141, some w4597, some w4362, some w474, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, some w11566, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w10317, none, none, none, none, none, none, none, none, some w140, some w13183,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526, none, some w14798, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords49 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 434991899425, 0, 590109713185, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 434991899410, 0, 590109713170,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 588967998550, 654885069910, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11112053297, 15691245857, 18630611505, 23245333281, 27186991665, 31229322017, 36951184417,
  40353899297, 45507564577, 0, 0, 15729124674, 18632702514, 23245333266, 27186993714, 31229322002,
  36881857074, 40353899282, 0, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 44901503507, 0, 0, 0, 0, 23245333284,
  28327948580, 32800675412, 36884328740, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 43774469957, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43798385784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830, 0, 2810782806, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22308732551703, group2_pathWords49, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords49.checked 22308732551703 = true from checked_of_cells (cells := group2_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1122, some w1, some w626, none, none, none, some w147, none, some w11, none, none,
  none, some w625, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w635, some w3183,
  none, some w3084, none, none, none, none, none, none, none, some w233, none, some w214,
  none, none, none, none, none, none, none, none, some w5, some w4413, some w126, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17975, some w18064, some w18111, some w3148, some w4149, some w1297, some w4596,
  some w79, some w41, none, none, some w17, some w18110, some w3147, some w4571, none, some w4793, none, none,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w19180, none, none,
  none, none, some w18230, some w4338, some w622, some w4597, some w4800, none, none, none, none, none,
  none, some w7332, some w532, some w7918, some w4801, none, none, none, none, none, none, none,
  some w96, some w471, some w1068, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w11131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group2_pathWords50 : PathTable 10 := ⟨#[
  0, 156071655985, 251665994785, 298123240225, 0, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298123240210, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371925332260, 436349841700,
  0, 589861368100, 0, 0, 0, 0, 0, 0, 0,
  453247177285, 0, 590149259845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 589821983350, 654885069910, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757424177, 15693599777, 18679833377, 23245333281, 27271865121, 32369885745, 36866335521,
  40926265905, 45507564577, 0, 0, 15729124674, 18679833362, 23245333266, 27271865106, 0,
  36866335506, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 44939166227, 0, 0, 0, 0, 23999426852,
  28327948580, 31769375012, 36884328740, 40105554212, 0, 0, 0, 0, 0,
  0, 28327948869, 31837065797, 36884329029, 40393445957, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2305270564, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group2_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22312490385943, group2_pathWords50, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords50.checked 22312490385943 = true from checked_of_cells (cells := group2_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w76, some w388, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w2390, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, some w254, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 591218950945, 654885409825,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32652022817, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785357367, group2_pathWords51, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords51.checked 22316785357367 = true from checked_of_cells (cells := group2_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w10431, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w3878, none, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w377, some w15, none, some w254, some w10229, some w3067, none,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1541, some w2544, some w11493, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w159, some w18706, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5495, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group2_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218807380, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373957924, 36951175460, 40930338084, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36903785046, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309448481, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group2_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785357463, group2_pathWords52, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords52.checked 22316785357463 = true from checked_of_cells (cells := group2_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w76, none, some w13, none, none,
  none, some w2, some w136, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w13381,
  some w2840, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, some w448, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w3825, none, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w321, some w15219, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w12601, none, none, none,
  none, none, none, none, none, some w11124, some w17638, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4756
]
private def group2_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 590460560485, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 27793175585, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22657213202, 0, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36903785030, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2544046661, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611206, 2544046662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586986104
]⟩

private def group2_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785361463, group2_pathWords53, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group2_pathWords53.checked 22316785361463 = true from checked_of_cells (cells := group2_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w147, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w8702, some w746, none, none, none, none, none, none, some w4, some w1244, some w31580,
  some w8066, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, none, some w837,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, none, none, none, none,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w3405, some w13085, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w321, some w15219, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w9135, some w2433, none,
  none, none, none, none, none, none, none, some w2660, some w12601, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group2_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 590460560980, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 590460560965, 654885070405, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36409779796, 40704747092, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36903785030, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2306486564, 2558144804, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2544046661, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group2_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785363479, group2_pathWords54, 3, [3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords54.checked 22316785363479 = true from checked_of_cells (cells := group2_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w10431, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w4415, none, some w790, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w2390, some w3162,
  some w10263, some w41, none, none, some w17, some w377, some w15, none, some w254, some w10229, some w3067, none,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2544, some w1403, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4752, none, some w4760,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group2_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 590460900385, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591214491220, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32652022817, 36410119201,
  40705086497, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36903806274, 40930338114, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36951175460, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306224420, 0, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group2_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785422871, group2_pathWords55, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords55.checked 22316785422871 = true from checked_of_cells (cells := group2_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, none, some w837,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w1388, some w4809, some w2993, none, none, none, none,
  none, some w146, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w159, some w8561, some w2125, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4759, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36947060004, 40930316884, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36950970966, 40930316886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2808431123, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785484439, group2_pathWords56, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords56.checked 22316785484439 = true from checked_of_cells (cells := group2_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5902, some w746, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, none, some w837,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w2448, some w583, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9139, some w2433, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group2_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591215535700, 654885070420, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36950970949, 40930316869, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309435684, 2558144804, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group2_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785486359, group2_pathWords57, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords57.checked 22316785486359 = true from checked_of_cells (cells := group2_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w7478, some w388, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w377, some w15, none, some w254, some w11456, some w3067, some w1695,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2544, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2429, none, some w17853, none, none,
  none, none, none, none, none, some w1372, none, some w6875, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591215875105, 654885409825,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36950992194, 40930338114, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36951175460, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2271416901, 0, 2808287813, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2805015638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785488407, group2_pathWords58, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords58.checked 22316785488407 = true from checked_of_cells (cells := group2_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1112, some w126, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, none, some w837,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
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
private def group2_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591215535190, 654885069910, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 0, 36951184417,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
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

private def group2_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785549847, group2_pathWords59, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords59.checked 22316785549847 = true from checked_of_cells (cells := group2_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w76, none, some w13, none, none,
  none, some w2, none, some w83, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w203, some w2494, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w4537, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w2526
]
private def group2_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1699193633, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275615830
]⟩

private def group2_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785615415, group2_pathWords60, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords60.checked 22316785615415 = true from checked_of_cells (cells := group2_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w147, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w8702, some w746, none, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w9495, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w12758, some w488, some w369, some w202, some w2442, none, some w837,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, none, some w3056, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w3405, some w13085, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w693, some w471, some w4364, none, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w13166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, some w4537, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, none, none, none, none,
  none, none, none, none, none, some w24430
]
private def group2_pathWords61 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 590460560980, 654885070420, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700388296600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289125937, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 0, 23123691939, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36409779796, 40704747092, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36409779286, 40704746582, 0, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 1699193633, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2306486566
]⟩

private def group2_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785617431, group2_pathWords61, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords61.checked 22316785617431 = true from checked_of_cells (cells := group2_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w147, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w13381,
  some w2840, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w18192, some w2442, none, some w837,
  some w79, some w41, none, none, some w17, some w377, some w26454, some w2494, none, none, none, none,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w4598, some w583, none, none, none, none, none, none, none,
  some w321, some w15219, some w4175, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3259, none, some w2660, some w12601, none, none, none,
  none, none, none, none, none, some w11124, some w17638, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group2_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 590460560485, 654885069925, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23160529697, 27187061537, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23160529682, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36903785029, 40930316869, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36903785030, 40930316870, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738740293, 0, 2275611205, 2544046661, 0, 0, 0,
  0, 0, 0, 0, 0, 2275611206, 2544046662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group2_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22316785623575, group2_pathWords62, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords62.checked 22316785623575 = true from checked_of_cells (cells := group2_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2178, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1857, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w1907, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w14996, some w820, some w837,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w134, none, some w4147, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w28023, some w4809, some w474, none, none, none, none,
  none, some w146, some w21, some w4598, some w583, some w588, none, none, none, none, none, none,
  some w159, some w18706, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9135, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908985905, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 590460560470, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27155528241, 31763634737, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181811619,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36903785044, 40930316884, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36903785029, 40930316869, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36903785046, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2306486564, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22317322224279, group2_pathWords63, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords63.checked 22317322224279 = true from checked_of_cells (cells := group2_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch82 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group2_seed0, group2_seed1, group2_seed2, group2_seed3, group2_seed4, group2_seed5, group2_seed6, group2_seed7, group2_seed8, group2_seed9, group2_seed10, group2_seed11, group2_seed12, group2_seed13, group2_seed14, group2_seed15, group2_seed16, group2_seed17, group2_seed18, group2_seed19, group2_seed20, group2_seed21, group2_seed22, group2_seed23, group2_seed24, group2_seed25, group2_seed26, group2_seed27, group2_seed28, group2_seed29, group2_seed30, group2_seed31, group2_seed32, group2_seed33, group2_seed34, group2_seed35, group2_seed36, group2_seed37, group2_seed38, group2_seed39, group2_seed40, group2_seed41, group2_seed42, group2_seed43, group2_seed44, group2_seed45, group2_seed46, group2_seed47, group2_seed48, group2_seed49, group2_seed50, group2_seed51, group2_seed52, group2_seed53, group2_seed54, group2_seed55, group2_seed56, group2_seed57, group2_seed58, group2_seed59, group2_seed60, group2_seed61, group2_seed62, group2_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
