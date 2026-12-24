module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment001
import all RamseyC11.EightEdgeEars.Part03Segment002
import all RamseyC11.EightEdgeEars.Part03Segment003
import all RamseyC11.EightEdgeEars.Part03Segment004
import all RamseyC11.EightEdgeEars.Part03Segment005
import all RamseyC11.EightEdgeEars.Part03Segment006
import all RamseyC11.EightEdgeEars.Part03Segment007
import all RamseyC11.EightEdgeEars.Part03Segment008
import all RamseyC11.EightEdgeEars.Part03Segment009
import all RamseyC11.EightEdgeEars.Part03Segment010
import all RamseyC11.EightEdgeEars.Part03Segment011
import all RamseyC11.EightEdgeEars.Part03Segment012
import all RamseyC11.EightEdgeEars.Part03Segment013
import all RamseyC11.EightEdgeEars.Part03Segment014
import all RamseyC11.EightEdgeEars.Part03Segment015


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group31_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w390, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3189, none, some w1801, some w135, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7849, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w6894, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w6132, some w639, some w326, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7251,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group31_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517986402865, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517846836820, 0, 654825427540, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18633818673, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 22592124579, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36350136916, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613665, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group31_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101123293847, group31_pathWords0, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords0.checked 20101123293847 = true from checked_of_cells (cells := group31_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3302, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, some w62, some w135, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w3144, some w6894, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w9300, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group31_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361473993265, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18633818643, 22592124579, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36810499668, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group31_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101123297815, group31_pathWords1, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group31_pathWords1.checked 20101123297815 = true from checked_of_cells (cells := group31_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w390, some w10426, some w9475, some w11, none, none,
  none, some w2, none, some w661, some w31115, some w6561, some w7486, none, none, none, none, some w1026,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w344,
  some w9444, some w5898, some w4035, some w667, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, none, some w749, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6471, none, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7419, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w9127, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w8454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group31_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517986402865, 581592884305, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 517923345730, 581592880450,
  654825428290, 0, 0, 0, 0, 283826948515, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517986390820, 581592883540, 654825431380, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 0, 32374150177, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32370209060, 0, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023138081,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841973540, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group31_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163159, group31_pathWords2, 2, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords2.checked 20109172163159 = true from checked_of_cells (cells := group31_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1456, some w68,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w503, some w639, some w165, none, none, none, none,
  none, some w87, some w2078, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group31_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 581592879685, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36349554980, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group31_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172169239, group31_pathWords3, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group31_pathWords3.checked 20109172169239 = true from checked_of_cells (cells := group31_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w3871, some w68,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, none, some w319, none, some w297, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6471, some w503, some w639, none, none, none, none, none,
  none, some w87, some w532, some w618, some w1240, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w3509, none, some w9127, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group31_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 581592879685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32370209060, 36349554980, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1416209185, 0, 2023138081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group31_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172173335, group31_pathWords4, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group31_pathWords4.checked 20109172173335 = true from checked_of_cells (cells := group31_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w68,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, none, none, none, some w297, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w2022, some w503, some w639, some w165, none, none, none, none,
  none, some w87, some w2078, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w6057, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group31_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 581592879685, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36349554980, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023383841,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group31_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172175383, group31_pathWords5, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group31_pathWords5.checked 20109172175383 = true from checked_of_cells (cells := group31_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w68,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, none, none, none, some w297, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w2022, some w503, some w639, some w165, none, none, none, none,
  none, some w671, some w2078, some w2447, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, some w6057, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10000, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group31_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 581592879685, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32374141220, 36349554980, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32369742405, 36949922373, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 2023383841,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019901971, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group31_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109239276055, group31_pathWords6, 3, [0, 2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords6.checked 20109239276055 = true from checked_of_cells (cells := group31_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, some w31486, some w1801, some w801, none, none, none, none, none, some w4, some w1456, some w10429,
  some w263, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, some w11423, some w639, some w165, none, none, none, none,
  none, none, none, some w27843, some w2215, some w897, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w4752, some w1442, some w4760,
  none, none, none, none, none, none, none, some w24428, some w10039, some w14833, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w10059
]
private def group31_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 582410768980, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 582410768965, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 36400673060, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 36400673061, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2306224420, 2557882660, 2843095332, 0, 0, 0,
  0, 0, 0, 0, 2306224421, 2557882661, 2843095333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887993
]⟩

private def group31_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762101911, group31_pathWords7, 2, [3, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords7.checked 20117762101911 = true from checked_of_cells (cells := group31_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w10429,
  some w263, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w2883, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w3825, none, some w254, some w2757, none, none,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2022, some w11423, some w639, some w165, none, none, none, none,
  none, some w638, some w15140, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group31_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 582410768965, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22657213217, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22657213202, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32374141220, 36400673060, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32654955077, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group31_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762109975, group31_pathWords8, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords8.checked 20117762109975 = true from checked_of_cells (cells := group31_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w390, some w5339, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, some w109,
  none, some w19676, some w1801, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, some w749, some w8542,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w18100, some w3653, some w277, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w8548, some w639, none, none, none, none, none,
  none, some w146, some w21, some w28020, some w2215, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17263,
  none, none, none, some w7270, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809
]
private def group31_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517986402865, 582410912305, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 590400918100, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 32374150177, 36400682017,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633814547, 23263212051, 27181681059,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36900057381, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164613409, 0, 0, 0,
  2306253601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556
]⟩

private def group31_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762163351, group31_pathWords9, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords9.checked 20117762163351 = true from checked_of_cells (cells := group31_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w390, some w5339, some w3880, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w2155,
  some w11643, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, some w211, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2883, none, some w749, some w8542,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w618, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w14612, some w7270, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24485
]
private def group31_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517986402865, 582410912305, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 362565628435, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657213217, 0, 32374150177, 36400682017,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36350136901, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 2040943649,
  2306253601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309379111
]⟩

private def group31_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762171415, group31_pathWords10, 2, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords10.checked 20117762171415 = true from checked_of_cells (cells := group31_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w59, some w1424, some w4859, some w1046, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w1456, some w10429,
  some w263, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, some w13470, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w17972, some w488, some w14920, some w2441, none, some w2390, some w7920,
  some w1483, some w8628, none, none, some w17, some w14919, some w2594, none, some w254, some w2757, some w6939, some w1695,
  none, none, none, none, none, none, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w18220, some w4579, some w2022, some w11423, some w639, some w165, none, none, none, none,
  none, some w18390, some w15140, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w19166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w14791, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14790
]
private def group31_pathWords11 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517983327265, 582407836705, 654775309345,
  728117957665, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 517986259525, 582410768965, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 714376034200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548017, 15728006177, 18633814817, 23263212321, 0, 32652022817, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18633814802, 23263212306, 0, 32373957954,
  36400489794, 40923456834, 45507372354, 0, 0, 0, 0, 0, 0,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23263129892,
  28614013220, 32374141220, 36400673060, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 28612694597, 32654955077, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2792559173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2790531960
]⟩

private def group31_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762232855, group31_pathWords11, 3, [4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords11.checked 20117762232855 = true from checked_of_cells (cells := group31_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, some w59, some w1424, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w1456, some w10429,
  some w263, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w4141, none, some w254, some w2757, none, none,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w2022, some w11423, some w639, some w165, none, none, none, none,
  none, some w638, some w11394, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, some w17632, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5222, some w2245, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group31_pathWords12 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 517986259525, 582410768965, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 32374141220, 36400673060, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32621400645, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 2539852357, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group31_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117829210647, group31_pathWords12, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords12.checked 20117829210647 = true from checked_of_cells (cells := group31_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w9417, none, some w390, some w5339, none, some w11, none, none,
  none, some w2085, some w9416, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w19607, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, some w488, none, none, none, some w749, some w8542,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4156, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w1054, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17231, none,
  none, none, some w24186, some w7270, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10000, some w1223,
  none, some w17923, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group31_pathWords13 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 362530054945, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298105545490, 362530054930, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 521949876805, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728006177, 0, 0, 0, 32374150177, 36400682017,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983000097, 0, 0, 0, 2038866721,
  2306253601, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019901971, 2271560211, 0, 2843099667, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group31_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117829214743, group31_pathWords13, 2, [0, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords13.checked 20117829214743 = true from checked_of_cells (cells := group31_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w10429,
  some w263, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, none, none, none, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2022, some w11423, some w639, some w165, none, none, none, none,
  none, some w638, some w2078, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, none, some w24327, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group31_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 582410768965, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32374141220, 36400673060, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32369742405, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 0,
  2275042081, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group31_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20126352036375, group31_pathWords14, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords14.checked 20126352036375 = true from checked_of_cells (cells := group31_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, some w5339, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3871, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w488, none, none, none, some w749, some w8542,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w297, some w362, none, some w381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w376,
  none, some w4618, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, some w9127, some w7270, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24179, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group31_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 582410912305, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517923344965, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728006177, 0, 0, 0, 32374150177, 36400682017,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36899734035, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 2023138081,
  2306253601, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2036679187, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group31_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20126352040471, group31_pathWords15, 2, [0, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords15.checked 20126352040471 = true from checked_of_cells (cells := group31_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w713, none, some w11739, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w13356, none, some w1801, some w1113, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w1644, some w1287,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w3280, none, some w18901, some w176, none, none,
  none, none, some w264, some w168, some w15130, some w13053, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w1504, some w2215, none, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w24913, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group31_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 517986403105, 0, 654825440545,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  517986394420, 0, 654825427540, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32373949729, 36950065953,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  32374149651, 0, 40926586179, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32374149684, 36950057268, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36350071621, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2590318900, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group31_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021182119, group31_pathWords16, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords16.checked 20238021182119 = true from checked_of_cells (cells := group31_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w14, some w448, some w15128, some w1287,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w1143, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w2283, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group31_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909921, 27793175585, 32374141985, 36950065953,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36945606228, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2590327585, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group31_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021186103, group31_pathWords17, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group31_pathWords17.checked 20238021186103 = true from checked_of_cells (cells := group31_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w8042, none, some w1801, some w801, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w158, some w111, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2022, some w10248, some w639, some w165, none, none, none, none,
  none, some w146, some w7896, some w2447, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4308, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group31_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986259540, 0, 654825427540, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36949922388, 40926589220, 45507555620, 0, 0, 0, 0,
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
  1450744356, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group31_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021186199, group31_pathWords18, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords18.checked 20238021186199 = true from checked_of_cells (cells := group31_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, some w977, none, some w8718, some w50, none, none, none, some w25,
  some w1589, some w1527, some w1038, none, some w11738, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w11737, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w7308, some w15, some w6456, some w1445, some w2341, some w124, some w88,
  none, none, none, some w6096, some w111, some w3655, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w1109, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14477, some w23758, none, none, none,
  some w3516, none, none, none, none, none, some w14528, none, none, none, some w7277, none,
  none, none, none, none, none, none, none, none, some w24805
]
private def group31_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 517986402610, 0,
  654735403570, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 517986402595,
  0, 654735403555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 654734173780, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633819922, 23211909906, 27180632482, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633819923, 23211909651, 27180632483,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946712148, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1098422819, 1453950739,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  1453950740, 0, 0, 0, 2557911572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586974053
]⟩

private def group31_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021215759, group31_pathWords19, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group31_pathWords19.checked 20238021215759 = true from checked_of_cells (cells := group31_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w977, none, some w8718, some w50, none, none, none, some w8002,
  some w19384, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w11735, none, none, none, none, none, none, some w31, some w833, some w3310,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w11311, some w1445, some w2341, some w124, some w88,
  none, none, none, some w6096, some w26396, some w3655, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17277, some w17332, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14528, none, none, none, some w10043, none,
  none, none, none, none, none, none, none, none, some w17703
]
private def group31_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 517986402610, 0,
  654735403570, 728121033010, 0, 0, 0, 298141118755, 362565628195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654733190740, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26868226610, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633819923, 22660351763, 27180632483,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1185515282, 1453950738, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950740, 0, 0, 0, 2557911828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586932805
]⟩

private def group31_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582269455, group31_pathWords20, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords20.checked 20100582269455 = true from checked_of_cells (cells := group31_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w30320, some w994, some w713, none, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, some w705, none, none, none, none, none, some w66, some w8693, none,
  some w1029, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26146, some w2441, none, none, none,
  some w80, some w449, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, some w1524, some w1196, none, none, none, none,
  none, none, none, none, some w1182, some w2128, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12465,
  some w14511, none, none, none, some w2283, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11078, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, some w14725, some w17955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17843
]
private def group31_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361709020705, 434923674145, 517986403105, 0, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 517986194245, 0, 654825362245, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18111637025, 23263212321, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 40926585140, 45507551540, 0, 0, 0, 0,
  0, 0, 0, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131977249, 1412917793, 0, 0,
  0, 2590327585, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950772, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 2590118725, 2844209765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2787194761
]⟩

private def group31_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143408167, group31_pathWords21, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords21.checked 19963143408167 = true from checked_of_cells (cells := group31_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w15526, some w994, some w713, none, some w8058, some w13, none, none,
  none, some w1775, some w15525, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w66, some w1405, some w5343,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w14939, some w2441, some w11312, some w10194, some w1287,
  some w80, some w1275, none, none, some w183, some w18134, some w2594, some w1725, some w11391, some w1314, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12465,
  some w14511, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11078, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w17691
]
private def group31_pathWords22 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 362565628705, 434923674145, 517986403105, 0, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 362565628690, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129704005, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18968245025, 23263212321, 26901781025, 32374145825, 36950065953,
  40926266145, 45507560225, 0, 0, 14049315234, 18968245010, 23263212306, 27182729634, 32374145810,
  36950065938, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131977249, 1412917793, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950772, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586015301
]⟩

private def group31_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963143414311, group31_pathWords22, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords22.checked 19963143414311 = true from checked_of_cells (cells := group31_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w30137, some w3, none, some w797, some w713, some w721, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w2155,
  none, none, none, none, none, none, none, none, none, none, some w30457, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w30795, none, some w19709,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w19706, none, none, none, none,
  none, none, none, none, none, none, some w19830, none, none, none, none, none,
  none, none, none, none, none, some w19907, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w5822, some w1287,
  some w80, some w449, none, none, some w25939, some w51, some w15, some w1550, some w2335, some w1314, some w85, some w204,
  none, none, none, some w6890, some w3653, none, none, some w2150, some w28559, none, none, none,
  none, none, some w26528, some w27026, none, some w18763, some w1524, none, none, none, none, none,
  none, some w27028, some w169, some w1504, some w28902, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w28186,
  some w28895, none, none, none, none, none, none, none, none, none, some w19008, some w29545,
  none, none, none, none, none, none, none, none, none, some w29548, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111, some w11153, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group31_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224792250145, 298089816865, 0, 434926880545, 517986403105, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298141118995, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 372211392820, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  457824146245, 0, 591203013445, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591201055015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123858040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714377078665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049515634, 18630613554, 23211909906, 27182930034, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18633819939, 23263212051, 0,
  0, 36946011459, 40922408259, 0, 0, 0, 0, 0, 23263212084,
  28614009140, 0, 36950188340, 40926585140, 0, 0, 0, 0, 0,
  0, 28614009669, 32373871429, 36350071621, 41447199557, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36950065959, 41445241127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241464, 44648567416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648572809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2557612869, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group31_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238021247527, group31_pathWords23, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group31_pathWords23.checked 20238021247527 = true from checked_of_cells (cells := group31_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w228, some w50, none, none, none, some w25,
  none, none, some w1038, none, some w227, some w56, none, none, none, none, some w27, some w344,
  none, none, some w4035, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w12792, some w15, some w1618, some w1445, some w2341, some w124, some w88,
  none, none, none, some w11274, some w111, some w2287, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11421, some w1315, some w1009, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14489, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group31_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517986402595,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18633818418, 23211909906, 27180702258, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633818403, 23211909651, 27180702243,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36350140756, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164613651, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group31_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238023279183, group31_pathWords24, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords24.checked 20238023279183 = true from checked_of_cells (cells := group31_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w977, none, some w8718, some w50, none, none, none, some w25,
  none, some w1527, some w1038, none, some w11738, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w7308, some w15, some w1618, some w1445, some w2341, some w124, some w88,
  none, none, none, some w6096, some w111, some w2287, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w15089, some w2296, some w1315, some w1009, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14489, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group31_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517986402610, 0,
  654735403570, 728121033010, 0, 0, 0, 298089816595, 0, 434890119715, 517986402595,
  0, 654735403555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633819922, 23211909906, 27180702258, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633819923, 23211909651, 27180702243,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32232351316, 36945622612, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164613651, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group31_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238023311887, group31_pathWords25, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords25.checked 20238023311887 = true from checked_of_cells (cells := group31_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, some w38, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, none,
  some w3443, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, some w448, some w18458, some w1287,
  some w80, some w283, none, none, some w17, some w2968, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, none, some w4616, none, none, none, none, none,
  none, some w4578, some w21, some w618, some w5573, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w37,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, none, some w25359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group31_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 0, 663161606725, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 27793175585, 31853130785, 36950065953,
  40926266145, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 0, 41447600420, 0, 0, 0, 0, 0,
  0, 28613743173, 32373936709, 36350136901, 41447600709, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 0, 2792895521, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group31_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100590617143, group31_pathWords26, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group31_pathWords26.checked 20100590617143 = true from checked_of_cells (cells := group31_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, none, some w5084, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w2969, some w14, some w1761, some w2293, some w1287,
  some w80, some w141, none, none, some w183, some w2968, some w15, none, some w2292, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9293, some w1524, some w1130, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5782
]
private def group31_pathWords27 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 0, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18633818913, 23211909921, 27182799393, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18633818898, 23211909906, 0, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36350071636, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911604
]⟩

private def group31_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238029570855, group31_pathWords27, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords27.checked 20238029570855 = true from checked_of_cells (cells := group31_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, some w215, none, none, none, none, none, none, some w66, some w8693, none,
  some w1029, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w14, some w1761, some w9261, some w1287,
  some w80, some w8634, none, none, some w183, some w2968, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w11389, some w266, some w1524, some w1196, none, none, none, none,
  none, some w308, some w169, some w15242, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11069, none, none, none, some w3380, none,
  none, none, none, none, none, none, none, none, some w14725
]
private def group31_pathWords28 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 517986194245, 0, 654825362245, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23211909921, 27182799393, 32267135521, 36950065953,
  40926266145, 45503239713, 0, 0, 14049315234, 18633818898, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32374137140, 36946650708, 40926585140, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36949857093, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445632052, 0, 0, 0, 2557878580, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590118725
]⟩

private def group31_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238029572647, group31_pathWords28, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords28.checked 20238029572647 = true from checked_of_cells (cells := group31_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w14, some w1761, some w9261, some w1287,
  some w80, some w449, none, none, some w183, some w2968, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w14727
]
private def group31_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23211909921, 27182799393, 32267135521, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633818898, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590475077
]⟩

private def group31_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238029574695, group31_pathWords29, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group31_pathWords29.checked 20238029574695 = true from checked_of_cells (cells := group31_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, none, some w713, none, some w13421, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, some w15589, none,
  some w19832, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w15701, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w14870, some w14878, some w2969, some w18173, some w1761, some w9261, some w1287,
  some w80, some w19062, none, none, some w183, some w2968, none, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w3144, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w18221, some w168, some w15088, none, some w19012, some w1130, none, none, none, none,
  none, some w18391, some w169, some w1504, some w19013, some w15425, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w15353, some w161,
  none, none, none, none, none, none, none, none, none, some w19167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5213, none, some w2283, some w25345, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12602, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17847
]
private def group31_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 0, 517986403105, 0, 662103807025,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 509650015045, 0, 663161541445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 663123858055, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899313713, 14049515553, 18633818913, 22607784481, 27182799393, 32267135521, 36950065953,
  40926266145, 43628516401, 0, 0, 14049315234, 18633818898, 0, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18633818643, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23263191348,
  27793170740, 31853125940, 0, 41447596340, 43507021396, 0, 0, 0, 0,
  0, 28613677893, 32373871429, 36350071621, 41447596869, 44686250821, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241128, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648567433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820641,
  0, 2590327585, 2790537249, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552448359, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790535817
]⟩

private def group31_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963155857959, group31_pathWords30, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group31_pathWords30.checked 19963155857959 = true from checked_of_cells (cells := group31_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, none, some w713, none, some w110, some w13, none, none,
  some w26, some w2, some w824, none, some w712, none, some w228, some w12, none, none, none, some w25,
  some w3557, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, none, none, none, none, none,
  some w80, some w449, none, none, some w183, none, none, none, none, none, some w85, some w88,
  none, none, none, none, none, none, none, none, some w9339, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, some w17206, some w23411, none,
  none, none, none, none, some w2283, some w25361, none, none, some w17227, none, none, none,
  none, none, some w3812, some w17850, none, none, none, none, none, none, none, none,
  some w3516, some w25360, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group31_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517986403090, 0,
  654820250530, 728121033490, 0, 0, 0, 298089816595, 371390554435, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 0, 0, 0, 0, 0,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 0, 0, 0,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40874975763, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 711427121, 881289761, 0, 0, 0, 0,
  0, 2590327585, 2792899361, 0, 0, 979862546, 0, 0, 0,
  0, 0, 2590327570, 2792899346, 0, 0, 0, 0, 0,
  0, 0, 0, 2557911571, 2792898851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group31_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238037959215, group31_pathWords31, 2, [0, 1, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords31.checked 20238037959215 = true from checked_of_cells (cells := group31_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w10132, some w245, some w11366, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w10131, some w258, some w11365, some w1314, some w85, some w204,
  none, none, none, some w158, some w4333, some w1373, some w5005, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17676
]
private def group31_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23263200033, 27188110113, 31853134625, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23263200018, 27188110098, 31853134610,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23263199763, 27188109843,
  31853134355, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911621
]⟩

private def group31_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238037959223, group31_pathWords32, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords32.checked 20238037959223 = true from checked_of_cells (cells := group31_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, none, some w131, none, some w228, some w50, none, none, none, some w25,
  none, none, some w921, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w4330, some w245, some w3982, none,
  some w4000, none, none, none, none, some w12792, some w4565, some w258, some w3981, some w2341, some w4173, some w88,
  none, none, none, some w11274, some w11295, some w1373, some w9264, some w1946, some w9339, some w93, none, none,
  none, none, some w563, some w82, some w15089, none, some w1315, some w1009, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w5283, none, none, none, none, none, none, none, none, some w781,
  some w113, some w8604, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17441, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group31_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508224447250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22690571041, 27188110113, 32285041441, 0,
  40874976033, 0, 0, 0, 0, 18633818418, 22690571026, 27188110098, 32285041426,
  36950065458, 40874976018, 45507564562, 0, 0, 0, 18633818403, 22690570771, 27188109843,
  32285041171, 36950065443, 40874975763, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32232351316, 0, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41391588438, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1990820883, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group31_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238040056335, group31_pathWords33, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group31_pathWords33.checked 20238040056335 = true from checked_of_cells (cells := group31_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w4861, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w10132, some w245, some w11366, some w1287,
  some w80, some w449, none, none, some w183, some w2968, some w10131, some w258, some w11365, some w1314, some w85, some w204,
  none, none, none, some w158, some w11295, some w1373, some w9264, none, some w9339, none, none, none,
  none, none, some w264, some w168, some w11369, none, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, none, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, some w2434, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group31_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23263200033, 27188110113, 31853134625, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633818898, 23263200018, 27188110098, 31853134610,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22690570771, 27188109843,
  32285041171, 0, 40874975763, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32263808596, 0, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 2586002791, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272
]⟩

private def group31_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238046347815, group31_pathWords34, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords34.checked 20238046347815 = true from checked_of_cells (cells := group31_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, some w228, some w50, none, none, none, some w25,
  none, none, some w1038, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w8030, none, some w4035, none, none, none, none, none, none, some w31, some w944, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, some w349, none, none, some w1445, none, some w124, none,
  none, none, none, some w1431, none, none, some w1446, none, some w123, none, none, none,
  none, none, none, none, some w1672, none, some w1315, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w113, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9961, some w6044, none, none,
  some w2427, none, some w2870, none, none, none, none, some w12472, none, none, some w6052, none,
  some w3516, none, none, none, none, none, none, none, some w14596, none, some w24705, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071
]
private def group31_pathWords35 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 0, 517986402595,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  509115310420, 0, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 0, 0, 32374150162,
  0, 40926265650, 0, 0, 0, 0, 18631729683, 0, 0,
  32374150163, 0, 40926265635, 0, 0, 0, 0, 0, 0,
  0, 31819706900, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983065874, 1164483122, 0, 0,
  1988731666, 0, 2557911826, 0, 0, 0, 0, 1164483107, 0,
  0, 1988731411, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 2020225556, 0, 2557096468, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543
]⟩

private def group31_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238088290895, group31_pathWords35, 2, [1, 2, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords35.checked 20238088290895 = true from checked_of_cells (cells := group31_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, none, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w6553, none, some w5084, none, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, none, some w2293, some w1287,
  some w80, some w1334, none, none, some w183, some w349, some w15, none, some w2292, some w1314, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w9293, some w1524, none, none, none, none, none,
  none, some w752, some w9257, some w1504, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w17209, none, some w9095,
  none, none, some w1499, none, none, none, none, none, none, some w6044, none, none,
  some w6054, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14595
]
private def group31_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  509115241300, 0, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 0, 32374149921, 36950065953,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 0, 32374149906,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36350071636, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 31819702581, 36350071621, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630449, 0, 1164483105, 0, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 1164483122, 0, 0,
  2019902226, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2020221236
]⟩

private def group31_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238088291111, group31_pathWords36, 3, [0, 1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords36.checked 20238088291111 = true from checked_of_cells (cells := group31_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w713, none, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w3821, some w12810, none, some w5822, some w1287,
  some w80, some w1334, none, none, some w183, none, some w4329, none, some w2335, some w1314, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w1143, some w1524, none, none, none, none, none,
  none, some w2332, some w11372, some w1504, some w11477, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17242,
  some w1786, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, none, some w14595, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords37 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18093742625, 22605765153, 0, 32374150193, 36950065953,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 22605695394, 0, 32374150194,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36945606228, 40926585140, 0, 0, 0, 0, 0,
  0, 28078904133, 32323539781, 36350071621, 40913474373, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130928673, 1450744353, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 0, 2020221236, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19963210388007, group31_pathWords37, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group31_pathWords37.checked 19963210388007 = true from checked_of_cells (cells := group31_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, none, some w110, some w13, none, none,
  none, some w2, some w136, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w2535, none, some w10194, some w1287,
  some w80, some w1334, none, none, some w183, some w349, some w2592, none, some w11391, some w1314, some w85, some w1358,
  none, none, none, some w1431, some w9216, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1524, none, none, none, none, none,
  none, some w2332, some w11372, some w1504, some w11477, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w11038, none, none,
  some w1640, none, some w1499, none, none, none, none, none, none, none, some w4310, none,
  some w6054, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 22658261793, 0, 32374145825, 36950065953,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 22658261778, 0, 32374145810,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 18631729683, 22658261523, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 28078904133, 32323539781, 36350071621, 40913474373, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714630193, 0, 0, 1451860769, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 1451860754, 0,
  2019902226, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238088299047, group31_pathWords38, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords38.checked 20238088299047 = true from checked_of_cells (cells := group31_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w1044, some w228, some w50, none, none, none, some w25,
  some w13286, none, some w1038, some w1327, some w227, some w56, none, none, none, none, some w27, some w344,
  some w10416, none, some w4035, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w683, none, none, none, none, some w124, some w88,
  none, none, none, some w678, none, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, some w1315, some w1588, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14467, some w2799, none, none,
  none, none, some w2870, some w1641, none, none, none, some w2800, none, none, none, none,
  some w3516, some w2166, none, none, none, none, none, none, none, none, some w7277, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7812
]
private def group31_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361205557795, 0, 517986402595,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517832091220, 0, 654825431380, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630611250, 0, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611235, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 40926589460, 43513312852, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 979863826, 1164413202, 0, 0,
  0, 0, 2557911826, 2844222738, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 2557911571, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719311753
]⟩

private def group31_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238289617487, group31_pathWords39, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords39.checked 20238289617487 = true from checked_of_cells (cells := group31_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, none, some w977, some w1044, some w228, some w50, none, none, none, some w25,
  some w744, none, some w1038, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w10416, none, none, some w461, none, none, none, none, none, some w31, some w31067, none,
  some w834, some w5632, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1478, none, some w15, none, none, none, some w124, some w88,
  none, none, none, none, some w111, none, none, none, some w123, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5280, some w8595, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14467, none, some w12485, none,
  none, none, some w2870, some w2964, none, none, none, none, some w11062, none, none, none,
  some w3516, some w6087, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24515, some w25366, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12642
]
private def group31_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517986402610, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 517986402595,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517832091220, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517832091205, 0, 654825431365, 700643309125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 0, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23211909651, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926585157, 43513312837, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 979863826, 0, 1416071442, 0,
  0, 0, 2557911826, 2844222482, 0, 0, 0, 0, 1416071443,
  0, 0, 0, 2557911571, 2844222483, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2436015685, 2792919365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719246217
]⟩

private def group31_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238289625615, group31_pathWords40, 2, [1, 2, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords40.checked 20238289625615 = true from checked_of_cells (cells := group31_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, some w845, some w977, some w1044, some w8718, some w50, none, none, none, some w8002,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w8690, some w311, some w11735, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  none, none, none, none, none, some w7308, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w6096, some w11304, some w3655, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w10184, some w1820, some w1315, some w1746, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, some w14669, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8416, some w10043, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group31_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 434890119730, 517986402610, 581519383090,
  654735403570, 728121033010, 0, 0, 0, 298141118755, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 591147398740, 654733190740, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633819922, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633819923, 23263211811, 27180632483,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32364537428, 36946671188, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2309379090, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796, 2557911828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group31_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100850696719, group31_pathWords41, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group31_pathWords41.checked 20100850696719 = true from checked_of_cells (cells := group31_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w1044, some w228, some w50, none, none, none, some w25,
  some w13286, none, some w1038, some w1327, some w227, some w56, none, none, none, none, some w27, none,
  some w10416, none, some w598, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w12792, some w15, some w1618, some w1445, some w2341, some w124, some w88,
  none, none, none, some w11274, some w111, some w2287, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w15107, some w18655, some w1315, some w1009, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14489, none, none, none, none,
  none, some w25365, none, none, none, none, none, none, none, none, none, some w12644
]
private def group31_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361205557795, 0, 517986402595,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517832091220, 0, 662265427540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18633818418, 23211909906, 27180702258, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633818403, 23211909651, 27180702243,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364471892, 36795754068, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164613651, 0,
  0, 0, 0, 0, 2792919331, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2719512148
]⟩

private def group31_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20238291714575, group31_pathWords42, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords42.checked 20238291714575 = true from checked_of_cells (cells := group31_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w30348, none, some w131, some w1044, none, some w50, none, none, none, none,
  some w30347, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w8690, none, none, some w461, none, none, none, none, none, some w31, some w30991, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w31762, some w3445, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25759, some w130, some w139, some w4330, some w245, some w3982, none,
  some w4000, none, none, none, some w26057, some w683, some w4565, some w258, some w3981, some w2341, some w4173, some w88,
  none, none, none, some w678, some w26406, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w10184, some w18653, some w1315, some w1746, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w5581, none, none, none, none, none, none, none, some w268,
  some w113, some w15389, none, none, none, none, none, none, none, none, some w28240, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17441, none,
  none, some w25347, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group31_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 363049161010, 0, 508224447250, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 363049160995, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509543028805, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 623368361095, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9569650833, 15729124673, 18630613553, 22690571041, 27188110113, 32285041441, 0,
  40874976033, 0, 0, 0, 15675459858, 18630611250, 22690571026, 27188110098, 32285041426,
  36950065458, 40874976018, 45507564562, 0, 0, 0, 18630611235, 22690572563, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32364537428, 36794771028, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43781735783, 0,
  0, 0, 0, 0, 0, 0, 0, 38960522568, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1990820883, 0, 0, 2790557971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group31_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100867441167, group31_pathWords43, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords43.checked 20100867441167 = true from checked_of_cells (cells := group31_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w1044, none, some w50, none, none, none, none,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w8690, none, none, some w461, none, none, none, none, none, some w31, some w944, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  none, none, none, none, some w1570, some w349, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w678, some w14953, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w18653, some w1315, some w1746, none, none, none, none,
  none, some w1816, some w11373, some w1422, some w11478, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, some w4310, none,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9107, none, some w14596, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group31_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22575347363, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36794771028, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 28078973253, 32323608901, 36350140741, 40913543493, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 1451860754, 0,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860756, 0, 2020225556, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group31_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100917772815, group31_pathWords44, 3, [1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group31_pathWords44.checked 20100917772815 = true from checked_of_cells (cells := group31_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w7441, none, some w713, some w807, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5333, none, some w5084, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w116, some w14, none, some w2293, some w1287,
  some w80, some w141, none, none, some w183, some w121, some w15, none, some w2292, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9293, some w1524, some w1036, none, none, none, none,
  none, some w752, some w169, some w1504, some w6493, some w1110, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14488,
  some w1106, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group31_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361742428705, 0, 517986403105, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517863548500, 0, 654825362260, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630611745, 23211909921, 0, 32374149921, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32374149906,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36350071636, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36350071621, 40926585141, 43507091301, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164612385, 1450742561, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group31_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20239094924071, group31_pathWords45, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords45.checked 20239094924071 = true from checked_of_cells (cells := group31_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w713, some w807, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, none, none, some w419, none, none, none, none, none, some w66, some w8693, none,
  some w1029, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w5819, some w1287,
  some w80, some w449, none, none, some w183, some w121, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, none, none, none, none,
  none, none, some w264, some w168, some w11389, some w266, some w1524, some w1196, none, none, none, none,
  none, some w308, some w169, some w15242, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w7412, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1788, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517986403105, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517986194245, 0, 654825362245, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 32366679585, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32374137140, 36946650708, 40926585140, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36949857093, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43592726919, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023366964, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20239094925863, group31_pathWords46, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group31_pathWords46.checked 20239094925863 = true from checked_of_cells (cells := group31_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, some w807, some w110, some w13, none, none,
  none, some w2, some w136, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w66, some w31078, none,
  some w1029, some w5089, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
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
  none, none, none, none, none, none, none, none, none, some w23380, none, some w3508,
  some w1106, none, none, none, none, some w6079, none, none, none, some w7770, some w1840, none,
  none, none, none, some w12687, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, some w17852
]
private def group31_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517863548485, 0, 654825362245, 696113460805, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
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
  0, 0, 0, 711428401, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2792919841, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 2792919826, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2792919877
]⟩

private def group31_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20239094932007, group31_pathWords47, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords47.checked 20239094932007 = true from checked_of_cells (cells := group31_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w7441, some w994, some w713, some w807, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, some w426, some w6569, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w2441, none, some w1901, some w1287,
  some w80, some w449, none, none, some w183, some w121, some w2594, some w1725, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w9269, some w1522, some w1524, some w1036, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14488,
  none, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854, some w5782, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group31_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361742428705, 434923674145, 517986403105, 581519514145, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 591129704020, 654765631060, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23263212321, 0, 31763700257, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 23263212306, 27182729634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366569044, 36945753684, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164612385, 0, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group31_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964217147943, group31_pathWords48, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group31_pathWords48.checked 19964217147943 = true from checked_of_cells (cells := group31_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w30322, none, some w713, some w807, some w13421, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w659, none, none, none, none, none, some w66, some w15589, none,
  some w19832, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w15701, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w14870, some w14878, some w116, some w1282, none, some w5816, some w1287,
  some w80, some w29549, none, none, some w183, some w121, some w26391, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w3144, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w18221, some w168, some w15088, some w10225, some w19012, some w29767, none, none, none, none,
  none, some w18391, some w169, some w1504, some w19013, some w15425, none, none, none, none, none, none,
  some w336, some w174, none, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w15353, some w161,
  none, none, none, none, none, none, none, none, none, some w5576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24076, none, some w2283, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12602, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25351
]
private def group31_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361744463905, 0, 517986403105, 581519514145, 662103807025,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 726674208340, 0, 0, 0, 0, 0,
  444690731845, 509650015045, 0, 663161541445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 663123858055, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899313713, 14049515553, 18630611745, 23211909681, 0, 31763699745, 36950065953,
  40926266145, 44648601633, 0, 0, 14049315234, 18630611730, 22609028994, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18633818643, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23263191348,
  27793170740, 31853125940, 36827211348, 41447596340, 45418575444, 0, 0, 0, 0,
  0, 28613677893, 32373871429, 36350071621, 41447596869, 44686250821, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241128, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43628516409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1990820401,
  0, 2590327585, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552448359, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2792890681
]⟩

private def group31_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964221211175, group31_pathWords49, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group31_pathWords49.checked 19964221211175 = true from checked_of_cells (cells := group31_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w7441, none, some w713, some w807, some w110, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, some w215, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w14, some w1761, some w9261, some w1287,
  some w80, some w449, none, none, some w183, some w2968, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w11369, some w10225, some w1524, some w1130, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group31_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361742428705, 0, 517986403105, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 661982312020, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 23211909921, 27182799393, 32267135521, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633818898, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32263808596, 36827211348, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group31_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20239103312423, group31_pathWords50, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords50.checked 20239103312423 = true from checked_of_cells (cells := group31_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w19393, none, some w713, some w807, none, some w13, none, none,
  none, none, some w19392, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w66, some w19564, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w19728, some w5366, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18016, some w18058, some w116, some w10132, some w12871, some w11366, some w1287,
  some w80, some w15424, none, none, some w183, some w121, some w10131, none, some w11365, some w1314, some w85, some w15423,
  none, none, none, some w158, some w11295, some w1373, some w9264, none, some w9339, none, none, none,
  none, none, some w264, some w168, some w9269, some w10225, some w1524, some w1036, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, some w7410, none, none, none, none, none, none, none, some w385,
  some w167, some w13164, none, none, none, none, none, none, none, none, some w18805, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24078, none, none, some w17850, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2588
]
private def group31_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 363049161505, 0, 517986403105, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 363049161490, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509525334085, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 631673083015, 696113448295, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11380492593, 15439587873, 18630611745, 23263200033, 27787500065, 31853134625, 36950065953,
  40926266145, 44648928033, 0, 0, 14049315234, 18630611730, 23263200018, 0, 31853134610,
  36950065938, 40926266130, 44648928018, 0, 0, 0, 18630613539, 22690570771, 27188109843,
  32285041171, 0, 40874975763, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366569044, 36827211348, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 43507090518, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43546854759, 0,
  0, 0, 0, 0, 0, 0, 0, 39479567688, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1990820914, 0, 0, 2792899346, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2719171943
]⟩

private def group31_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964233794087, group31_pathWords51, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords51.checked 19964233794087 = true from checked_of_cells (cells := group31_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w7441, none, some w713, some w807, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w116, some w26389, none, some w1901, some w1287,
  some w80, some w1334, none, none, some w183, some w121, some w14957, none, some w2335, some w1314, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, some w10225, some w1524, some w1036, none, none, none, none,
  none, some w2332, some w11372, some w1504, some w11477, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w1106, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8388, none, some w14595, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361742428705, 0, 517986403105, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630611745, 22608898593, 0, 31763700257, 36950065953,
  40926266145, 45506446113, 0, 0, 14049315234, 18630611730, 22608901794, 0, 32374150194,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 36827211348, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 28078904133, 32323539781, 36350071621, 40913474373, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1450742561, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860532, 0, 2020221236, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19964284125735, group31_pathWords52, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group31_pathWords52.checked 19964284125735 = true from checked_of_cells (cells := group31_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, some w977, none, none, some w50, none, none, none, none,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w344,
  some w31116, some w5898, some w4035, none, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, none, none,
  none, none, none, none, some w436, some w51, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w4985, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9271, some w1272, some w1315, none, none, none, none, none,
  none, some w400, some w27376, some w5015, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w7419, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7256, none, some w5488, some w8416, none, none,
  none, none, none, none, none, none, some w24064, some w24316, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24444
]
private def group31_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517923348820, 581592883540, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32370209300, 36349555220, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32370209301, 36349555221, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 1989816852, 2271883796, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816853, 2271883797, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309166439
]⟩

private def group31_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109172163151, group31_pathWords53, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords53.checked 20109172163151 = true from checked_of_cells (cells := group31_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, none, some w713, none, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w31113, some w3193, some w5084, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w1282, none, some w902, some w1287,
  some w80, some w141, none, none, some w183, some w11263, none, none, some w917, some w1314, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, none, none, none, none, none,
  none, some w752, some w27374, some w4792, some w6493, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, some w6506, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, some w6854, none, none,
  none, none, none, none, none, none, some w12543, some w24315, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14662
]
private def group31_pathWords54 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517923279700, 581592814420, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909681, 0, 32369885985, 36950065953,
  40926266145, 45507564321, 0, 0, 14049315234, 18075847074, 0, 0, 32369885970,
  36950065938, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32370204981, 36349550901, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 43506821511, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 2271879476, 0, 0, 0, 0, 0,
  0, 0, 0, 1989812533, 2271879477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309109095
]⟩

private def group31_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19971733209895, group31_pathWords54, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords54.checked 19971733209895 = true from checked_of_cells (cells := group31_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, none, some w977, none, some w228, some w50, none, none, none, some w25,
  some w1589, none, some w1038, none, some w227, some w56, none, none, none, none, some w27, none,
  some w401, none, none, none, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, none, some w1540, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w5518, some w111, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w563, some w82, some w9271, some w1272, some w1315, none, none, none, none, none,
  none, some w675, some w1402, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, some w23657, none, some w24138, none,
  none, none, none, none, none, none, some w7256, none, some w5488, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group31_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517986402610, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 0, 517986402595,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 17556871730, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17556871715, 23211909651, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32370209300, 36349555220, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 1410767395,
  0, 2023137811, 0, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 1989816852, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group31_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20246611117583, group31_pathWords55, 3, [2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group31_pathWords55.checked 20246611117583 = true from checked_of_cells (cells := group31_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, none, some w59, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w265, none, none, none, none, none, none, none, none, some w4, some w1456, some w68,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w158, some w111, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2022, some w503, some w639, some w165, none, none, none, none,
  none, some w87, some w2078, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, some w2429, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4973
]
private def group31_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 0, 517983327265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 581592879685, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374141220, 36349554980, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 2271416901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309100391
]⟩

private def group31_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20246611120663, group31_pathWords56, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group31_pathWords56.checked 20246611120663 = true from checked_of_cells (cells := group31_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w713, none, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w1282, none, some w902, some w1287,
  some w80, some w449, none, none, some w183, none, some w4329, none, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, none, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9969,
  some w23664, none, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909681, 0, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 22605695394, 0, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550705, 1412864545, 0, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19971733213735, group31_pathWords57, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group31_pathWords57.checked 19971733213735 = true from checked_of_cells (cells := group31_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, none, some w110, some w13, none, none,
  none, some w2, some w136, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w340, some w14, none, some w902, some w1287,
  some w80, some w1275, none, none, some w183, some w359, some w15, none, some w917, some w1314, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, none, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w8592, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, none,
  some w3509, none, some w9126, none, none, none, none, none, none, none, some w7772, none,
  some w24135, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18916942625, 23211909921, 0, 32369885985, 36950065953,
  40926266145, 45507560225, 0, 0, 14049315234, 18916942610, 23211909906, 0, 32369885970,
  36950065938, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506755975, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 0, 1416209185, 0, 2023113505,
  0, 0, 0, 0, 0, 0, 0, 1416209170, 0,
  2023113490, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20246611124775, group31_pathWords58, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group31_pathWords58.checked 20246611124775 = true from checked_of_cells (cells := group31_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w30319, some w994, some w713, some w6558, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, some w4863, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2208, some w2441, none, none, some w1287,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, some w1520, some w1524, none, none, none, none, none,
  none, none, none, some w1504, some w2394, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w455, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23508,
  some w9984, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, none, some w6854, some w5782, none,
  none, none, none, none, none, none, none, some w2111, some w24618, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24619
]
private def group31_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 361709005345, 434923674145, 517986403105, 580698675745, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 696111371860, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700705, 23263212321, 0, 0, 36950065953,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 36349550900, 40926585140, 0, 0, 0, 0, 0,
  0, 0, 0, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131846177, 1452831521, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 0, 2271879476, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357, 2527204165, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2527204216
]⟩

private def group31_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19971733340711, group31_pathWords59, 2, [0, 3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group31_pathWords59.checked 19971733340711 = true from checked_of_cells (cells := group31_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w3709, some w68,
  some w3443, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3570, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4132, some w4765, some w2969, some w14, none, some w4787, some w2809,
  some w5841, some w283, none, none, some w17, some w2968, some w15, none, some w4152, none, some w267, none,
  none, none, none, none, none, none, some w297, some w512, some w16, some w92, none, none,
  none, none, some w4332, some w22, some w4786, some w503, some w4616, some w2902, none, none, none, none,
  none, some w4578, some w2497, some w618, some w2503, some w4384, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w4378, some w2257,
  none, none, none, none, none, none, none, none, none, some w4180, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066, none, some w14679, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group31_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509650080325, 581592879685, 663161606725, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123792775, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548273, 15194280993, 18633818913, 23211909921, 0, 32273486881, 35342668833,
  40863421473, 43896951841, 0, 0, 15729124674, 18633818898, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263195428,
  27793174820, 31853130020, 36349554980, 41447600420, 45474132260, 0, 0, 0, 0,
  0, 28613743173, 31834968645, 36350136901, 40391348805, 44686316101, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237048, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648502153, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533, 0, 2527269445, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group31_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109180551703, group31_pathWords60, 3, [4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group31_pathWords60.checked 20109180551703 = true from checked_of_cells (cells := group31_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4188, none, some w713, none, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w2771, none, some w215, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2969, some w18173, some w1761, some w902, some w1287,
  some w80, some w449, none, none, some w183, some w2968, some w9215, none, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, some w1130, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7777, none, some w5213, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords61 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361724549665, 0, 517986403105, 0, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  516220950100, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633818913, 22607784481, 27182799393, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633818898, 22607784354, 0, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1453949729, 0, 1990820641,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19971741598247, group31_pathWords61, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group31_pathWords61.checked 19971741598247 = true from checked_of_cells (cells := group31_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w1044, none, some w50, none, none, none, none,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w8690, none, none, some w461, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  none, none, none, none, none, some w683, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w678, some w14953, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9271, some w1272, some w1315, some w1746, none, none, none, none,
  none, some w239, some w1402, some w1422, some w3546, some w1203, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7256, none, some w5488, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group31_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611250, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22575347363, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32370209300, 36349555220, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36350140741, 40926589253, 43790206821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 1989816852, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group31_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20109440598543, group31_pathWords62, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords62.checked 20109440598543 = true from checked_of_cells (cells := group31_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group31_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w7441, none, some w713, some w807, none, some w13, none, none,
  none, none, none, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1282, none, some w902, some w1287,
  some w80, some w449, none, none, some w183, some w121, some w14957, none, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, some w1036, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4965, none, some w3512, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group31_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361742428705, 0, 517986403105, 581519514145, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909681, 0, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630611730, 22608901794, 0, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452941620, 0, 1989812532, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group31_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19972806951463, group31_pathWords63, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group31_pathWords63.checked 19972806951463 = true from checked_of_cells (cells := group31_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch79 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group31_seed0, group31_seed1, group31_seed2, group31_seed3, group31_seed4, group31_seed5, group31_seed6, group31_seed7, group31_seed8, group31_seed9, group31_seed10, group31_seed11, group31_seed12, group31_seed13, group31_seed14, group31_seed15, group31_seed16, group31_seed17, group31_seed18, group31_seed19, group31_seed20, group31_seed21, group31_seed22, group31_seed23, group31_seed24, group31_seed25, group31_seed26, group31_seed27, group31_seed28, group31_seed29, group31_seed30, group31_seed31, group31_seed32, group31_seed33, group31_seed34, group31_seed35, group31_seed36, group31_seed37, group31_seed38, group31_seed39, group31_seed40, group31_seed41, group31_seed42, group31_seed43, group31_seed44, group31_seed45, group31_seed46, group31_seed47, group31_seed48, group31_seed49, group31_seed50, group31_seed51, group31_seed52, group31_seed53, group31_seed54, group31_seed55, group31_seed56, group31_seed57, group31_seed58, group31_seed59, group31_seed60, group31_seed61, group31_seed62, group31_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group32_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, some w8051, some w110, some w13, none, none,
  none, some w2, none, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w31576, some w5084, none, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, none, some w9281, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, none, some w9280, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w1322, some w11437, some w1524, none, none, none, none, none,
  none, some w752, some w169, some w28019, some w6493, none, none, none, none, none, none, none,
  some w862, some w9296, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, some w23384, none, some w7766,
  none, none, none, some w250, none, none, none, none, none, some w6838, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854
]
private def group32_pathWords0 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 582410912545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 590400852820, 654825362260, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 0, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 0, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32373871444, 36900053300, 40926585140, 0, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36900053301, 40926585141, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36400403286, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564913, 0, 1164417569, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164417586, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476
]⟩

private def group32_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20255201051431, group32_pathWords0, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords0.checked 20255201051431 = true from checked_of_cells (cells := group32_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w704, none, some w713, some w8051, none, some w13, none, none,
  none, none, none, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w4412, none, none, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w3821, some w12809, none, some w9281, some w914,
  some w80, some w982, none, none, some w183, none, some w4329, none, some w9280, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w6128, some w11437, some w1524, none, none, none, none, none,
  none, some w1870, some w169, some w1504, some w13083, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17241,
  some w1786, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12499, none, none, some w6854, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group32_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361691126305, 0, 517986403105, 582410912545, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 582406452820, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18093742625, 22605699617, 0, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 22605695394, 0, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32650638932, 36900053300, 40926585140, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36350071621, 40645038917, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1130863137, 1450744353, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450811956, 0, 0, 2271879476, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group32_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19980323148327, group32_pathWords1, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords1.checked 19980323148327 = true from checked_of_cells (cells := group32_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w713, some w8051, some w110, some w13, none, none,
  none, some w2, some w136, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, some w2883, none, some w9281, some w914,
  none, none, none, none, none, none, some w3825, none, some w9280, some w988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w169, some w1504, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1979,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12448, none, none,
  some w2280, none, some w24192, some w250, none, none, none, none, none, none, some w4309, none,
  some w24191, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6848, some w2111, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12586
]
private def group32_pathWords2 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 517986403105, 582410912545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 0, 22657213217, 0, 32655098657, 36899734305,
  0, 0, 0, 0, 0, 0, 22657213202, 0, 32655098642,
  36899734290, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373871429, 36350071621, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714564657, 0, 0, 1450812193, 0, 2040939297,
  2271560481, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  2040939282, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309108839
]⟩

private def group32_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20255201059367, group32_pathWords2, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords2.checked 20255201059367 = true from checked_of_cells (cells := group32_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w845, some w977, some w9458, some w8718, some w50, none, none, none, some w8002,
  none, none, some w1038, some w9457, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w11735, none, none, none, none, none, none, some w31, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, none,
  none, none, none, none, some w1740, some w377, some w15, some w14998, some w1445, some w15196, some w124, some w88,
  none, none, none, some w6096, some w11304, some w3655, some w1446, some w13000, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w13025, some w1315, none, none, none, none, none,
  none, some w2019, some w86, some w1422, some w11471, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23539, none, none,
  none, some w10021, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8416, some w24633, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group32_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517986402610, 582410912050,
  654735403570, 728121033010, 0, 0, 0, 298141118755, 0, 0, 517986402595,
  582410912035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654733190740, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27180636722, 32374150162,
  36400682002, 40926265650, 45507564562, 0, 0, 0, 18633819923, 23263211811, 27180632483,
  32374150163, 36400682003, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36900057620, 40926589460, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36350140741, 40645108037, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164613394, 0, 0,
  0, 2306253586, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796, 2540319252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group32_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20117762130447, group32_pathWords3, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords3.checked 20117762130447 = true from checked_of_cells (cells := group32_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, none, some w994, some w713, some w8051, some w8058, some w13, none, none,
  none, some w1775, none, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w14920, some w2441, some w8488, some w9281, some w914,
  some w80, some w982, none, none, some w183, some w14919, some w2594, some w1725, some w9280, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, none, some w11437, some w1524, none, none, none, none, none,
  none, some w1870, some w169, some w1504, some w13083, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7766,
  none, none, none, some w250, some w2327, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854, some w24632, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group32_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 0, 434923674145, 517986403105, 582410912545, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18633814817, 23263212321, 27182733857, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18633814802, 23263212306, 27182729634, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36900053300, 40926585140, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36350071621, 40645038917, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417569, 0, 0, 0,
  2271560481, 2539995937, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476, 2540314932, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group32_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19980323275303, group32_pathWords4, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords4.checked 19980323275303 = true from checked_of_cells (cells := group32_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w7440, none, some w977, some w9458, none, some w50, none, none, none, none,
  none, none, some w1038, some w9457, none, some w56, none, none, none, none, some w27, none,
  some w8690, some w31461, none, some w461, none, none, none, none, none, some w31, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, none,
  none, none, none, none, some w1740, some w377, some w15, none, some w1445, some w15196, some w124, some w88,
  none, none, none, some w678, some w14953, none, some w1446, some w13000, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w10184, some w13025, some w1315, some w1746, none, none, none, none,
  none, some w2019, some w86, some w1422, some w11471, some w1203, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, none, none,
  none, some w10021, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8416, none, some w25079,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group32_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361205557810, 0, 517986402610, 582410912050,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  582410912035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517831108180, 582255617620, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 0, 32374150162,
  36400682002, 40926265650, 45507564562, 0, 0, 0, 18630611235, 22575347363, 0,
  32374150163, 36400682003, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32364537428, 36900057620, 40926589460, 43781748308, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36350140741, 40645108037, 43790206821, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2306253586, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883796, 0, 2736354900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group32_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20118030533135, group32_pathWords5, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords5.checked 20118030533135 = true from checked_of_cells (cells := group32_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w7441, none, some w713, some w8051, none, some w13, none, none,
  none, none, none, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w5333, some w31463, none, some w419, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w116, some w26388, none, some w9281, some w914,
  some w80, some w982, none, none, some w183, some w121, some w14957, none, some w9280, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, none, none, none, none, none,
  none, none, some w1617, some w168, some w27442, some w11437, some w1524, some w1036, none, none, none, none,
  none, some w1870, some w169, some w1504, some w13083, some w1110, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4747,
  none, none, none, some w250, none, some w6079, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6854, none, some w14743,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group32_pathWords6 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361742428705, 0, 517986403105, 582410912545, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 582288057940, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630611745, 22608833057, 0, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630611730, 22608901794, 0, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 32532244052, 36900053300, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36350071621, 40645038917, 43507091301, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164415777, 0, 0, 0,
  2271560481, 0, 2792919841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271879476, 0, 2721674836, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group32_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19981396886055, group32_pathWords6, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords6.checked 19981396886055 = true from checked_of_cells (cells := group32_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w713, some w8051, some w110, some w13, none, none,
  none, some w2, none, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w5892, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, some w5363, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, none, none, none, none, some w902, some w914,
  none, some w982, none, none, none, none, none, none, some w917, some w988, none, some w1015,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w385,
  none, some w2763, none, none, none, none, none, none, none, none, none, some w161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6832, none, none,
  none, none, some w9129, some w250, none, some w1537, none, none, none, none, none, none,
  some w24180, some w1021, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w2588, none, none, none, none, none, none,
  none, none, none, some w1595
]
private def group32_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 517986403105, 582410912545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108018040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 0, 0, 0, 0, 32369885985, 36899734305,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 32369885970,
  36899734290, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 0, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714495025, 0, 0, 0, 0, 2036679457,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  2036679442, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2721339000
]⟩

private def group32_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20263790985767, group32_pathWords7, 2, [0, 1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords7.checked 20263790985767 = true from checked_of_cells (cells := group32_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, some w152, some w11, none, none,
  some w26, some w2, some w136, none, some w977, none, some w151, some w50, none, none, none, none,
  some w195, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1764, some w749, some w290,
  some w4605, some w41, none, none, some w1478, some w359, some w15, some w2076, some w1445, some w292, some w4604, some w88,
  none, none, none, none, some w1598, some w554, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11050, none, some w829, none,
  some w3260, none, none, none, none, none, none, none, some w8383, none, some w6852, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group32_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 654820287265,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793179185, 32374150177, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793178930, 32374150162,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 0, 23211910163, 27793179155,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070274, 0, 1450744370, 0,
  1985258258, 0, 0, 0, 0, 0, 0, 0, 1416071587,
  0, 2023375379, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group32_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338050591, group32_pathWords8, 3, [1, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group32_pathWords8.checked 20650338050591 = true from checked_of_cells (cells := group32_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w137, none, some w390, some w2559, some w152, some w11, none, none,
  none, some w2, some w136, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w205, some w1956, none, some w0, none, none, none, none, some w7, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w4, some w13347, none,
  some w263, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14874, some w599, some w340, some w14, some w1764, some w749, some w290,
  some w4605, some w41, none, none, some w17, some w359, some w15, none, none, some w292, some w4604, none,
  none, none, none, some w134, some w2330, some w554, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6470, some w9300, some w639, some w474, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w3069, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25368
]
private def group32_pathWords9 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 362514326305, 0, 517986402865, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  581519970835, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517846836805, 0, 654825427525, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147823665, 15729124385, 18916942625, 23211909921, 27793179185, 32374150177, 36344996641,
  40926225185, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344996626, 40926225170, 0, 0, 0, 0, 18630611475, 22657143315, 27793179155,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365586004, 36810499668, 40926589220, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43798525509, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 2792919621
]⟩

private def group32_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650874921495, group32_pathWords9, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords9.checked 20650874921495 = true from checked_of_cells (cells := group32_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w390, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, none, some w205, some w3000, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w3715,
  some w263, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1764, some w749, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, none, some w6103, some w554, some w5010, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w8548, some w639, none, none, none, none, none,
  none, some w638, some w21, some w618, some w6938, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, none, some w7270, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group32_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 517986402865, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 517986402835,
  582410912275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 590400918085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793179185, 32374150177, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27793179155,
  32655098387, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36900057380, 40926589220, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36350136901, 40645104197, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 0,
  2306253601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group32_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20667517911575, group32_pathWords10, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group32_pathWords10.checked 20667517911575 = true from checked_of_cells (cells := group32_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w5610, some w977, none, some w151, some w50, none, none, none, some w25,
  some w1010, some w5889, some w1038, none, some w541, some w56, none, none, none, none, some w27, some w344,
  none, none, some w4035, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, some w436, some w6892, some w15, some w6460, some w1445, some w292, some w18902, some w88,
  none, none, none, some w5801, some w111, some w6461, some w1446, some w957, some w18903, some w93, none, none,
  none, none, some w563, some w82, some w895, some w11421, some w1315, none, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group32_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690878770, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 444690878755, 517986402595,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654825431380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 15729124626, 20024091922, 23211909906, 27793179922, 32374150162,
  36344996626, 40926594322, 45507564562, 0, 0, 0, 20024091923, 23211909651, 27793179923,
  32374150163, 36344996371, 40926594323, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36350140756, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group32_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20787776995919, group32_pathWords11, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords11.checked 20787776995919 = true from checked_of_cells (cells := group32_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, some w152, none, none, none,
  some w26, some w2, some w136, none, some w977, none, some w151, some w50, none, none, none, some w25,
  some w744, none, some w1038, none, some w541, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, some w290,
  some w4605, none, none, none, some w1478, some w359, some w15, some w2076, some w1445, some w292, some w4604, some w88,
  none, none, none, some w1463, some w111, some w2288, some w1446, some w957, some w7398, some w93, none, none,
  none, none, some w563, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11049, none,
  some w1786, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group32_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 362514326035, 0, 517986402595,
  0, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 36344996641,
  40926225185, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27793178930, 32374150162,
  36344996626, 40926225170, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27793178915,
  32374150163, 36344996371, 40926224915, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070273, 0, 1450744353, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group32_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20787777004047, group32_pathWords12, 3, [0, 2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group32_pathWords12.checked 20787777004047 = true from checked_of_cells (cells := group32_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w712, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w7312, some w1142, some w10194, some w1287,
  some w80, some w1275, none, none, some w183, none, some w5525, some w1128, some w11391, some w1314, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w957, some w7398, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11159
]
private def group32_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 22657145377, 27793179425, 32374145825, 36950065953,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 23211910194, 27793179410, 32374145810,
  36950065938, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344996371, 40926224915, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585867365
]⟩

private def group32_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20512899097127, group32_pathWords13, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords13.checked 20512899097127 = true from checked_of_cells (cells := group32_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w6192, some w977, some w5621, some w151, some w50, none, none, none, some w8002,
  some w1010, some w5608, some w1038, some w5901, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w11735, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, some w7003, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w290,
  some w2985, none, none, none, none, some w7308, some w15, some w7322, some w1445, some w292, some w124, some w88,
  none, none, none, some w6096, some w1598, some w7865, some w1446, some w7380, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w1820, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, some w11479, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14669, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10053
]
private def group32_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 435043201330, 517986402610, 591167648050,
  654820287250, 728121033010, 0, 0, 0, 298141118755, 371390562595, 435043201315, 517986402595,
  591167648035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654733190740, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654733190230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36344996641,
  40926267953, 0, 0, 0, 0, 18633819922, 23211909906, 27190200082, 32374150162,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18633819923, 23211910163, 27190200083,
  32374150163, 36947978003, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946671188, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40920917078, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309379090, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327160
]⟩

private def group32_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650338075151, group32_pathWords14, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords14.checked 20650338075151 = true from checked_of_cells (cells := group32_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w1776, some w592, some w1927, some w713, some w1752, some w8058, some w13, none, none,
  none, some w1775, some w591, some w1926, some w712, some w1751, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, some w426, some w6569, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, some w5626, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2250, some w1142, some w5822, some w1287,
  some w80, some w449, none, none, some w183, some w5238, some w2331, some w1128, some w2335, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, some w8574, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group32_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298141119265, 371390563105, 435043201825, 517986403105, 591167648545, 654768957985,
  728121033505, 0, 0, 0, 298141119250, 371390563090, 435043201810, 517986403090, 591167648530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 654765631060, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 654765630550, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22726341409, 27793179425, 32374150193, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18633819954, 22726341394, 27793179410, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40922948694, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group32_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20512899220007, group32_pathWords15, 3, [0, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords15.checked 20512899220007 = true from checked_of_cells (cells := group32_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w131, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2805, some w245, some w3982, some w290,
  some w4000, none, none, none, none, some w51, some w2884, some w258, some w3981, some w292, some w4173, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24665
]
private def group32_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508224447250, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211582241, 27188110113, 32285041441, 36344996641,
  40874976033, 0, 0, 0, 0, 18630613554, 23211582226, 27188110098, 32285041426,
  36344996626, 40874976018, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2554411621
]⟩

private def group32_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650354819599, group32_pathWords16, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords16.checked 20650354819599 = true from checked_of_cells (cells := group32_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w10132, some w1142, some w11366, some w1287,
  some w80, some w449, none, none, some w183, none, some w10131, some w1128, some w11365, some w1314, some w85, some w204,
  none, none, none, some w158, some w11300, some w1373, some w9264, some w957, some w9339, none, none, none,
  none, none, some w264, some w168, none, none, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24670
]
private def group32_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23263200033, 27793179425, 31853134625, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23263200018, 27793179410, 31853134610,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211581971, 27188109843,
  32285041171, 36344996371, 40874975763, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2554538597
]⟩

private def group32_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20512915866151, group32_pathWords17, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords17.checked 20512915866151 = true from checked_of_cells (cells := group32_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w3399, some w290,
  some w3849, none, none, none, some w1570, some w349, some w15, some w2076, some w3664, some w292, some w3848, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, none, some w1315, none, none, none, none, none,
  none, some w1816, some w11373, some w1422, some w11478, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3260, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2871
]
private def group32_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 32318464801, 36344996641,
  40908399393, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793178930, 32318464786,
  36344996626, 40908399378, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 28078973253, 32323608901, 36350140741, 40913543493, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985258258, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586920295
]⟩

private def group32_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20650405151247, group32_pathWords18, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords18.checked 20650405151247 = true from checked_of_cells (cells := group32_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w209, some w7860, some w1142, some w7885, some w1287,
  some w80, some w1334, none, none, some w183, none, some w7316, some w1128, some w7348, some w1314, some w85, some w1358,
  none, none, none, some w1431, some w111, none, some w7350, some w957, some w7396, none, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1524, none, none, none, none, none,
  none, some w2332, some w11372, some w1504, some w11477, none, none, none, none, none, none, none,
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
private def group32_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18630613537, 23229776673, 27793179425, 31819711265, 36950065953,
  40926266145, 45506446113, 0, 0, 14049315234, 0, 23229776658, 27793179410, 31819711250,
  36950065938, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  32318464531, 36344996371, 40908399123, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 40926585140, 0, 0, 0, 0, 0,
  0, 28078904133, 32323539781, 36350071621, 40913474373, 0, 0, 0, 0,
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

private def group32_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20512966197799, group32_pathWords19, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords19.checked 20512966197799 = true from checked_of_cells (cells := group32_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, some w5078, some w151, some w50, none, none, none, some w25,
  some w1010, none, some w1038, some w5077, some w541, some w56, none, none, none, none, some w27, none,
  some w10416, none, none, some w461, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w290,
  some w3850, none, none, none, none, some w683, some w15, some w2076, some w1445, some w292, some w124, some w88,
  none, none, none, some w678, some w111, some w2288, some w1446, some w957, some w123, some w93, none, none,
  none, none, some w563, some w82, some w15107, some w18655, some w1315, some w1588, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24483,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24516
]
private def group32_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 581519970610,
  654820287250, 728121033010, 0, 0, 0, 298089816595, 371390562595, 0, 517986402595,
  581519970595, 654820286995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517832091220, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36344996641,
  40926267937, 0, 0, 0, 0, 18630611250, 23211909906, 27793178930, 32374150162,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27793178915,
  32374150163, 36344996371, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364471892, 36795754068, 40926589460, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2309379091, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2436015736
]⟩

private def group32_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20788045431311, group32_pathWords20, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords20.checked 20788045431311 = true from checked_of_cells (cells := group32_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w24, some w4834, some w3, some w592, none, some w713, some w2091, some w152, some w13, none, none,
  none, some w2, some w591, none, some w712, some w2090, some w151, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  some w5333, none, none, some w419, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, some w1142, some w3833, some w1287,
  some w80, some w449, none, none, some w6090, some w121, some w15, some w1128, some w3661, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w9269, some w10225, some w1524, some w1036, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1021, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868
]
private def group32_pathWords21 : PathTable 10 := ⟨#[
  0, 182946518065, 247084698145, 298089816865, 371390563105, 0, 517986403105, 581519971105, 654820287265,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 0, 517986403090, 581519971090,
  654820287250, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  517863548500, 0, 0, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 27793179425, 31764157217, 36950065953,
  40926266145, 45507564593, 0, 0, 15442793634, 18630611730, 23211909906, 27793179410, 31764157202,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366569044, 36827211348, 40926585140, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group32_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20788850737703, group32_pathWords21, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords21.checked 20788850737703 = true from checked_of_cells (cells := group32_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w2089, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w2088, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w7462, some w846,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w18490, some w290,
  some w2985, none, none, none, none, some w51, some w15, some w2076, some w1445, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w9271, some w1272, some w1315, none, none, none, none, none,
  none, some w239, some w1402, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14525, none,
  some w3260, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group32_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517918204705, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517918204690, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517923348805, 581592883525, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32369887793, 36344996641,
  40926267953, 0, 0, 0, 0, 18630613554, 23211909906, 27793178930, 32374150162,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32370209300, 36349555220, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452949810, 0,
  1985258258, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group32_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20658927976975, group32_pathWords22, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group32_pathWords22.checked 20658927976975 = true from checked_of_cells (cells := group32_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, none, some w2615, some w13, none, none,
  none, none, some w591, none, some w712, none, none, some w12, none, none, none, some w25,
  none, none, some w4641, none, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w1142, some w902, some w1287,
  some w80, some w449, none, none, some w183, none, some w5525, some w1128, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w11378, some w957, some w2079, none, none, none,
  none, none, some w264, some w168, some w8517, some w1520, some w1524, none, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11077, none, some w24065, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6848
]
private def group32_pathWords23 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 0, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517918204435,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27793179425, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 23211910194, 27793179410, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369887779, 36344996371, 40926267939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36349550900, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452950305, 0, 1989821217,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990333253
]⟩

private def group32_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20521489023527, group32_pathWords23, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group32_pathWords23.checked 20521489023527 = true from checked_of_cells (cells := group32_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w2093, some w152, none, none, none,
  some w26, some w2, some w769, none, some w977, some w2092, some w151, some w50, none, none, none, none,
  some w1010, none, some w1038, some w9457, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, some w290,
  some w3674, none, none, none, some w1740, some w377, some w15, some w2076, some w1445, some w292, some w3673, some w88,
  none, none, none, none, some w1598, some w2288, some w1446, some w13000, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w13025, some w1315, none, none, none, none, none,
  none, some w2019, some w86, some w1422, some w11471, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4309, none,
  none, some w10021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group32_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 590395777825, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517986402610, 590395777810,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 517986402595,
  582410912035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 36344996641,
  40639963937, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793178930, 32374150162,
  36344996626, 40639963922, 45507564562, 0, 0, 0, 0, 23211910163, 27793178915,
  32374150163, 36400682003, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36900057620, 40926589460, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36350140741, 40645108037, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  0, 2306253586, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group32_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20667517911567, group32_pathWords24, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group32_pathWords24.checked 20667517911567 = true from checked_of_cells (cells := group32_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w592, none, some w713, some w8051, some w2615, some w13, none, none,
  none, none, some w591, none, some w712, some w8050, none, some w12, none, none, none, some w25,
  none, none, none, some w4646, some w541, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, none, some w6997,
  some w1029, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w209, some w11302, some w1142, some w9281, some w914,
  some w80, some w982, none, none, some w183, none, some w11301, some w1128, some w9280, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w957, some w8568, none, none, none,
  none, none, some w1617, some w168, none, some w11437, some w1524, none, none, none, none, none,
  none, some w1870, some w169, some w1504, some w13083, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2111
]
private def group32_pathWords25 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 371390563105, 0, 517986403105, 582410912545, 654820287025,
  728121033505, 0, 0, 0, 0, 371390563090, 0, 517986403090, 582410912530,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  590395777555, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 590400852805, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630613537, 23212999457, 27793179425, 32655098657, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 0, 23212999442, 27793179410, 32655098642,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36344996371, 40639963667, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36900053300, 40926585140, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36350071621, 40645038917, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309100357
]⟩

private def group32_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20530078958119, group32_pathWords25, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group32_pathWords25.checked 20530078958119 = true from checked_of_cells (cells := group32_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w390, none, some w2224, some w11, none, none,
  some w26, some w2, some w285, some w477, some w977, none, some w9476, some w50, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w27, some w4637,
  some w7465, none, some w19770, some w397, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1601, some w2293, some w4356,
  some w13115, some w141, none, none, some w17, some w51, some w15, some w1600, some w2292, some w18638, some w13114, some w142,
  none, none, none, none, none, some w1354, some w424, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, some w9278, some w13054, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615
]
private def group32_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517986402610, 0,
  654825444370, 728121033010, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558740, 444690936340,
  517986398740, 0, 654825566740, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183521, 32374149921, 36350153761,
  40926597921, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374149906,
  36350153746, 40926597906, 45507564306, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374075924, 36950061588, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346
]⟩

private def group32_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093856543, group32_pathWords26, 3, [1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords26.checked 21200093856543 = true from checked_of_cells (cells := group32_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w852,
  some w1985, none, some w8722, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1601, some w2293, some w4356,
  some w13115, some w141, none, none, some w17, some w51, some w15, some w1600, some w2292, none, some w13114, some w142,
  none, none, none, some w522, none, some w2749, some w424, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2021, some w3407, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w24067, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group32_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517986398500, 0, 654825566500, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183521, 32374149921, 36350153761,
  40926597921, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374149906,
  0, 40926597906, 45507564306, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 1990537508, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group32_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093856663, group32_pathWords27, 3, [3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords27.checked 21200093856663 = true from checked_of_cells (cells := group32_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w983, some w1, some w3, some w78, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w2, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  some w1011, none, some w122, none, none, none, none, none, none, some w4, some w8693, none,
  some w263, some w154, none, none, none, none, none, none, some w251, none, none, none,
  none, none, none, none, none, none, none, some w403, none, none, none, none,
  none, none, none, none, none, none, some w723, none, none, none, none, none,
  none, none, none, none, none, some w1330, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w1260, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w15, some w4779, some w1259, some w1314, some w85, some w204,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w11389, some w502, some w639, some w1196, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w2128, none, none, none, none, none, none,
  some w15125, some w13048, none, none, none, none, none, none, none, none, none, some w28163,
  some w13150, none, none, none, none, none, none, none, none, none, some w18997, some w13201,
  none, none, none, none, none, none, none, none, none, some w19151, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11079, none, none, none, some w2283, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14725, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group32_pathWords28 : PathTable 10 := ⟨#[
  0, 165232137265, 251665994785, 298089816865, 371390559265, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517985411380, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517986194245, 0, 654825427525, 728120824645, 0, 0, 0, 0,
  0, 0, 517985284390, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183155815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662837470840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709794883465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32374080289, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183794, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374137140, 36345360676, 40926589220, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 45507552069, 0, 0, 0,
  0, 0, 0, 32374080294, 36948947238, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948947559, 41427341927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427347064, 44362180216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362262409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941153, 0, 0,
  0, 2590327585, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590118725, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group32_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093858359, group32_pathWords28, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group32_pathWords28.checked 21200093858359 = true from checked_of_cells (cells := group32_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, some w661, none, none, some w7486, none, none, none, none, some w1026,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w3303,
  some w9444, none, some w122, some w667, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w436, some w51, some w15, some w11336, some w12954, some w12996, some w363, some w1132,
  none, none, none, none, none, some w12879, some w424, some w512, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w12953, some w502, some w639, some w1131, none, none, none, none,
  none, some w400, some w21, some w618, some w4808, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w3807, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850
]
private def group32_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  654825428290, 0, 0, 0, 0, 283826948515, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690928420,
  517986390820, 0, 654820651300, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793183026, 32374149426,
  36350137666, 40926290706, 45507563826, 0, 0, 0, 0, 0, 27793183011,
  32374080019, 36950065683, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149412, 36345360676, 40926589220, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36350136901, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 1985622308, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094
]⟩

private def group32_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093856343, group32_pathWords29, 3, [3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords29.checked 21200093856343 = true from checked_of_cells (cells := group32_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3822, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w4564, some w2667, some w2749, some w424, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2872
]
private def group32_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18699810337, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183251,
  32374080019, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2590327315
]⟩

private def group32_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093858455, group32_pathWords30, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords30.checked 21200093858455 = true from checked_of_cells (cells := group32_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w852,
  some w1985, none, some w8722, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w8468, some w8469, some w3822, some w14, some w1601, some w2293, some w4356,
  some w13115, some w141, none, none, some w17, some w51, some w15, some w1600, some w2292, none, some w13114, some w142,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w9279, some w618, some w1240, some w919, none, none, none, none, none, none,
  some w8525, some w23, none, none, none, none, none, none, none, none, none, some w8557,
  some w35, none, none, none, none, none, none, none, none, none, some w8589, some w37,
  none, none, none, none, none, none, none, none, none, some w8613, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group32_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  517986398500, 0, 654825566500, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008561, 14404843041, 18699810337, 23211909921, 27793183521, 32374149921, 36350153761,
  40926597921, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793183506, 32374149906,
  0, 40926597906, 45507564306, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374137141, 36350136901, 40926589509, 45507551541, 0, 0, 0,
  0, 0, 0, 32374075686, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948873831, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41426167416, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44343388041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2844222001, 0, 0, 0, 0, 0, 0,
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

private def group32_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093858583, group32_pathWords31, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords31.checked 21200093858583 = true from checked_of_cells (cells := group32_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w11658, some w231, some w59, none, some w1380, some w11, none, none,
  some w26, some w240, some w11657, some w788, some w422, none, some w8060, some w50, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w5884, none,
  some w5894, none, some w550, none, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6444, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, some w1343, some w3160, some w607, some w363, some w88,
  none, none, none, none, none, some w1354, some w424, some w512, some w16, some w93, none, none,
  none, none, some w12846, some w82, some w8526, some w10247, some w1315, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w12949, some w3406, none, none, none, none, none, none, none, none, none, some w13047,
  some w3168, none, none, none, none, none, none, none, none, none, some w13149, some w2990,
  none, none, none, none, none, none, none, none, none, some w13200, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14535, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11170
]
private def group32_pathWords32 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 389104939585, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 251665994770, 299196965650, 389104939330, 444690940210, 517983327250, 0,
  654818563090, 728121033010, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 389104939540, 0,
  517985415700, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18699810353, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 27793183762, 32374088466,
  36946990098, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374080019, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 24319058708,
  27793175060, 32374141460, 36949078548, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32374079798, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948939623, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427220088, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360230793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1519941170, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590187845
]⟩

private def group32_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093860383, group32_pathWords32, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords32.checked 21200093860383 = true from checked_of_cells (cells := group32_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w206, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w240, none, some w119, some w712, none, some w4203, some w12, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6444, some w2492, some w448, some w1260, some w1287,
  some w80, some w3073, none, none, some w17, some w3823, some w2491, some w4779, some w1259, some w1314, some w85, some w204,
  none, none, none, none, none, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w2022, some w3845, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14534, none, none, none, some w2283, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w4131, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17830
]
private def group32_pathWords33 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 389104940065, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 299196965650, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810353, 24319058721, 27793175585, 32374080289, 36950065953,
  40926266145, 45507556385, 0, 0, 15729124674, 18699810354, 24319058706, 27793183794, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374141220, 36949078308, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941169, 0, 0,
  0, 2590327585, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844222277, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772658057
]⟩

private def group32_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093860407, group32_pathWords33, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group32_pathWords33.checked 21200093860407 = true from checked_of_cells (cells := group32_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w133, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w4564, some w2667, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w2022, some w3845, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11079, none, none, none, some w1759, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group32_pathWords34 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 361422690865, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 18699810339, 24319058451, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374141220, 36949078308, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941153, 0, 0,
  0, 2557911841, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group32_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093862423, group32_pathWords34, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group32_pathWords34.checked 21200093862423 = true from checked_of_cells (cells := group32_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w3968, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w3653, some w2749, some w424, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w639, none, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, some w5027, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23560, none, none, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, some w4123
]
private def group32_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18633819937, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 23263212051, 27793183251,
  32374080019, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168536083, 0,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group32_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093921943, group32_pathWords35, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords35.checked 21200093921943 = true from checked_of_cells (cells := group32_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w2667, some w2886, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11079, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24789
]
private def group32_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 24319058451, 27289743891,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1519941153, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912613
]⟩

private def group32_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200093923863, group32_pathWords36, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords36.checked 21200093923863 = true from checked_of_cells (cells := group32_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w109,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w26217, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w12798, none, some w2749, some w424, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w639, some w326, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14496,
  none, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4123
]
private def group32_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18696602161, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18696602131, 0, 27793183251,
  32374080019, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168537633, 0, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911844
]⟩

private def group32_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200098050711, group32_pathWords37, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords37.checked 21200098050711 = true from checked_of_cells (cells := group32_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w12798, some w2667, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14496,
  some w11079, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12507, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w12634
]
private def group32_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18696602131, 24319058451, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168537633, 1519941153, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1519941156, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590474821
]⟩

private def group32_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200098052631, group32_pathWords38, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group32_pathWords38.checked 21200098052631 = true from checked_of_cells (cells := group32_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, none, some w363, none,
  none, none, none, some w2286, some w3653, some w2886, some w424, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w6466, some w502, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, some w4123, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group32_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18699809299, 23263212051, 27289743891,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 36345360676, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group32_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200098116119, group32_pathWords39, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group32_pathWords39.checked 21200098116119 = true from checked_of_cells (cells := group32_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w522, none, some w3275, some w15105, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w146, some w1945, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17234, none,
  none, none, none, none, some w7275, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w10030, some w17949, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17762
]
private def group32_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 17807411619, 0, 28079112723,
  32323748371, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983065889, 0, 0, 0, 0,
  0, 2556797729, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2556772883, 2844152339, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735888009
]⟩

private def group32_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200160965271, group32_pathWords40, 3, [0, 2, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group32_pathWords40.checked 21200160965271 = true from checked_of_cells (cells := group32_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w390, none, some w3318, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w749, some w1523,
  some w353, some w41, none, none, some w17, some w349, some w15, none, none, none, some w363, none,
  none, none, none, some w12798, none, some w3275, some w15105, some w512, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, some w326, none, none, none, none,
  none, some w671, some w5258, some w618, some w5842, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14496,
  none, none, none, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17662
]
private def group32_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517986402865, 0, 654825570865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32374150177, 36950065713,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 40926290706, 0, 0, 0, 0, 18696602131, 0, 28079112723,
  32323748371, 36950065683, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32323605061, 36350136901, 40913539653, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168537633, 0, 0, 0,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557096228
]⟩

private def group32_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200165159447, group32_pathWords41, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords41.checked 21200165159447 = true from checked_of_cells (cells := group32_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w3694, some w1, some w3179, some w15546, some w231, some w390, some w3875, some w3318, some w11, none, none,
  some w26, some w3178, some w15545, some w788, some w977, some w9452, some w7488, some w50, none, none, none, none,
  none, some w63, some w205, some w3194, some w1909, some w0, none, none, none, none, some w9424, some w3558,
  some w11696, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w11281, some w5246, some w2748, some w5547, some w350,
  some w353, some w41, none, none, some w17, some w7309, some w5245, some w2807, some w6125, some w360, some w363, some w88,
  none, none, none, none, none, some w368, some w6122, some w512, some w16, some w93, none, none,
  none, none, some w18235, some w82, some w6920, some w997, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4314
]
private def group32_pathWords42 : PathTable 10 := ⟨#[
  0, 156120869425, 251665994785, 298910655265, 384523973185, 444690940465, 517986402865, 581608751665, 654825570865,
  728121033265, 0, 0, 251665994770, 298910655250, 384523972930, 444690940210, 517986402610, 581608751410,
  654825570610, 728121033010, 0, 0, 0, 0, 0, 444690940435, 517986402835,
  581608751635, 654825570835, 728121033235, 0, 0, 0, 0, 384523973140, 444686021140,
  517902840340, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18681915953, 24032748321, 27792876321, 32368927521, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18681915954, 24032748306, 27792876306, 32368927506,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  31852937747, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 24032748308,
  27793175060, 32369160724, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271585042
]⟩

private def group32_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21204388823583, group32_pathWords42, 3, [1, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group32_pathWords42.checked 21204388823583 = true from checked_of_cells (cells := group32_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3865, some w120, some w713, none, some w4204, some w13, none, none,
  some w26, some w2, some w824, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  some w3557, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w7331, some w1260, some w1287,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1845, some w1259, some w1314, some w85, some w88,
  none, none, none, some w158, some w111, some w1354, some w1446, some w1946, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10044
]
private def group32_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390554945, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 371390554435, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27793183793, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793175570, 32374080274,
  36950065938, 40926266130, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374150163, 36950065443, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911877
]⟩

private def group32_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21337532809775, group32_pathWords43, 3, [2, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords43.checked 21337532809775 = true from checked_of_cells (cells := group32_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w7488, some w50, none, none, none, some w25,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, some w344,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w436, some w51, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w1446, some w1946, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w895, some w997, some w1315, none, none, none, none, none,
  none, some w400, some w86, some w1422, some w4808, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group32_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  654825570610, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729124626, 18630613554, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374150163, 36950065443, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36350140741, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group32_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21337532809807, group32_pathWords44, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords44.checked 21337532809807 = true from checked_of_cells (cells := group32_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, some w974, some w231, some w59, none, some w1380, some w11, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, some w25,
  none, some w63, some w205, none, some w1909, some w0, none, none, none, none, some w125, none,
  some w145, none, some w122, none, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w225, none, none, none,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, none, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w2492, some w987, some w3161, some w188,
  some w353, some w41, none, none, some w17, some w3823, some w2491, none, some w3160, none, some w363, none,
  none, none, none, some w158, some w111, some w1321, some w424, some w512, some w16, some w92, none, none,
  none, none, some w4772, some w22, some w2022, some w3845, some w639, some w165, none, none, none, none,
  none, some w87, some w21, some w2447, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, none, none, none, none, none, none, none, none, some w5022,
  some w3168, none, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, some w149, some w6057, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7783, some w2066, none, none, none, none, none,
  none, none, none, none, some w11112
]
private def group32_pathWords45 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 361491887665, 444690940465, 517983327265, 0, 654818563105,
  728121033265, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690940435, 517986402835,
  0, 654825570835, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 24319058721, 27793183777, 32374088481, 36946990113,
  40926290721, 45507564577, 0, 0, 15729124674, 18699810354, 24319058706, 0, 32374088466,
  0, 40926290706, 0, 0, 0, 0, 18630613539, 23211909651, 27793183779,
  32374080019, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 24319058724,
  27793174820, 32374141220, 36949078308, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36949922373, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 1737073441, 2023383841,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073221, 1990398533, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366966
]⟩

private def group32_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21337532813847, group32_pathWords45, 3, [0, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group32_pathWords45.checked 21337532813847 = true from checked_of_cells (cells := group32_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w7488, some w50, none, none, none, some w25,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, none,
  none, some w311, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w7308, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, some w6096, some w111, some w1354, some w1446, some w1946, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w1315, none, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, some w10269, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9097, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group32_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  654825570610, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18633819922, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 18633819923, 23211909651, 27793183763,
  32374150163, 36950065443, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40920885846, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168738067, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group32_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21337532842511, group32_pathWords46, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords46.checked 21337532842511 = true from checked_of_cells (cells := group32_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, none, some w7488, some w50, none, none, none, some w25,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w26216, some w15, some w1343, some w1445, some w2341, some w363, some w88,
  none, none, none, some w26215, some w111, some w1354, some w1446, some w1946, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w15089, some w997, some w1315, some w1009, none, none, none, none,
  none, some w675, some w86, some w1422, some w5280, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23561, none, none, none, none,
  some w3516, none, none, none, none, none, none, none, none, none, some w7277
]
private def group32_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 0,
  654825570610, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18696601906, 23211909906, 27793183762, 32374150162,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 18696601891, 23211909651, 27793183763,
  32374150163, 36950065443, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32232351316, 36345360916, 40926589460, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36350140741, 40926585157, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1168537619, 0,
  0, 0, 0, 2557911571, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557911572
]⟩

private def group32_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21337534906895, group32_pathWords47, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords47.checked 21337534906895 = true from checked_of_cells (cells := group32_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, some w788, some w131, none, some w7488, some w50, none, none, none, none,
  none, some w731, some w1038, none, some w7487, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w9471, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w11241, some w130, some w5522, some w4330, some w4776, some w3982, none,
  some w353, none, none, none, some w7305, some w5800, some w4565, some w5809, some w3981, some w2341, some w363, some w88,
  none, none, none, none, some w26582, some w1354, some w1446, some w1946, some w13116, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w13092, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17227, none, none, none,
  none, none, some w7802, none, none, none, none, none, none, none, none, none,
  some w611
]
private def group32_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508224447250, 0,
  654825570610, 728121033010, 0, 0, 0, 0, 0, 444690940195, 517986402595,
  0, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653927884135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9568680001, 15729124673, 19451454241, 22690571041, 27787633441, 32285041441, 0,
  40926290721, 0, 0, 0, 15659926546, 19451454226, 22690571026, 27787633426, 32285041426,
  36950065458, 40926290706, 45507564562, 0, 0, 0, 0, 24267735331, 27793183763,
  32374150163, 36950065443, 40926598163, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40870492758, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 979862546, 0, 0, 0,
  0, 0, 2554700562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2557891603
]⟩

private def group32_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21200110633487, group32_pathWords48, 3, [1, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords48.checked 21200110633487 = true from checked_of_cells (cells := group32_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w713, none, some w4204, some w13, none, none,
  none, none, none, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w11731, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, some w11251, some w209, some w26585, some w8491, some w1260, some w1287,
  some w80, some w7983, none, none, some w183, none, some w26584, some w8490, some w1259, some w1314, some w85, some w7982,
  none, none, none, some w10121, some w11295, some w10152, some w9264, none, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w13093, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, some w17206, none, none,
  none, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, some w3812
]
private def group32_pathWords49 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653960324455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 14100617761, 18630613537, 24267735841, 27289731873, 32374080289, 36950065953,
  40926266145, 44400395041, 0, 0, 14049315234, 0, 24267735826, 27289731858, 32374080274,
  36950065938, 40926266130, 44400395026, 0, 0, 0, 19451453971, 22690570771, 27787633171,
  32285041171, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40872520278, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 711427121, 0, 0, 0, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2590327570
]⟩

private def group32_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21062671680039, group32_pathWords49, 3, [0, 1, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group32_pathWords49.checked 21062671680039 = true from checked_of_cells (cells := group32_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, none, some w120, some w713, some w358, some w4204, some w13, none, none,
  none, none, none, some w119, some w712, some w357, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w1509, none, some w428, none, none, none, none, none, none, some w66, some w5892, some w416,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w799, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w1282, some w7331, some w902, some w1287,
  some w80, some w449, none, none, some w183, none, none, some w4779, some w917, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, some w7892, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w8517, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w1480, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, some w2763, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9969,
  none, none, some w17438, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11104
]
private def group32_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 0, 444690940705, 517986403105, 581593023265, 654825571105,
  728121033505, 0, 0, 0, 0, 0, 444690940690, 517986403090, 581593023250,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517918564660, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 517923279685, 581592814405, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 696108018055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909681, 27793183793, 32369885985, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 0, 0, 27793183794, 32369885970,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32369910291, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32370204980, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 31837000517, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43541424519, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550705, 0, 0, 1990542113,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985618228
]⟩

private def group32_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21071244837415, group32_pathWords50, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group32_pathWords50.checked 21071244837415 = true from checked_of_cells (cells := group32_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w977, some w9458, some w7488, some w50, none, none, none, none,
  none, some w731, some w1038, some w9457, some w7487, some w56, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, some w6998,
  some w834, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, some w3993,
  some w353, none, none, none, some w1740, some w377, some w15, some w1343, some w1445, some w3992, some w363, some w88,
  none, none, none, none, none, some w1354, some w1446, some w13000, some w13116, some w93, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1422, some w11471, none, none, none, none, none, none, none,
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
private def group32_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517986402610, 582410912050,
  654825570610, 728121033010, 0, 0, 0, 0, 0, 444690940195, 517986402595,
  582410912035, 654825570595, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 590400921925, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 36899758881,
  40926290721, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374150162,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32374150163, 36400682003, 40926598163, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36350140741, 40645108037, 0, 0, 0, 0,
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

private def group32_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21217273725455, group32_pathWords51, 3, [1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords51.checked 21217273725455 = true from checked_of_cells (cells := group32_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w592, some w120, some w713, none, some w4204, some w13, none, none,
  none, some w2, some w591, some w119, some w712, none, some w4203, some w12, none, none, none, some w25,
  none, none, none, none, some w541, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1029, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w1142, some w1260, some w1287,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1128, some w1259, some w1314, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w957, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w1524, none, none, none, none, none,
  none, some w308, some w169, some w1504, some w2394, none, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, some w829, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w5782, none,
  none, none, none, none, none, none, none, none, some w10044
]
private def group32_pathWords52 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371390563105, 444690940705, 517986403105, 0, 654825571105,
  728121033505, 0, 0, 0, 298089816850, 371390563090, 444690940690, 517986403090, 0,
  654825571090, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 654820286995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654825362245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793179425, 32374080289, 36950065953,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27793179410, 32374080274,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36344996371, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926585140, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36350071621, 40926585669, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 1450744370, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557911604, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911877
]⟩

private def group32_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨21887288623655, group32_pathWords52, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords52.checked 21887288623655 = true from checked_of_cells (cells := group32_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w15506, none, some w3, some w823, none, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, some w1491, none, some w75, none, some w12, none, none, none, some w1360,
  none, none, none, some w31742, none, some w9509, none, none, none, none, some w15520, some w344,
  some w72, some w15657, some w746, some w1781, none, none, none, none, none, none, none, some w547,
  none, some w154, none, none, none, none, none, none, some w5335, none, some w31964, none,
  none, none, none, none, none, none, none, some w5344, none, none, none, none,
  none, none, none, none, none, none, some w5360, none, none, none, none, none,
  none, none, none, none, none, some w5370, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1501, some w14, some w6459, some w8521, some w15198,
  some w80, some w449, none, none, some w436, some w51, some w15, none, some w4351, some w7932, some w85, some w1132,
  none, none, none, none, some w2073, none, none, some w9330, some w15300, some w1251, none, none,
  none, none, none, some w11334, some w895, some w10251, some w3545, some w1196, none, none, none, none,
  none, some w400, some w3984, some w15248, some w1182, some w2304, none, none, none, none, none, none,
  some w479, some w27854, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w11522, none, none, none, none, none, none, none, none, none, some w711, some w10329,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w5501, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w17855,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group32_pathWords53 : PathTable 10 := ⟨#[
  0, 165232129105, 0, 298089816865, 361760323105, 0, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 296661518755, 0, 0, 0,
  591218742595, 0, 728120825155, 0, 0, 0, 0, 348537788980, 444690800980,
  517982987860, 591218938420, 654885070420, 728121020980, 0, 0, 0, 0, 0,
  0, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517983195430, 0, 654885277990, 0, 0, 0, 0,
  0, 0, 0, 0, 591149732455, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662302697080, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701238503305,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18162939425, 23211909921, 27793175633, 32373941841, 36409988641,
  40926266145, 45507564593, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373949714,
  36951183666, 40926266130, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  0, 36951183651, 40926057795, 45507563811, 0, 0, 0, 0, 0,
  27793174868, 32373940564, 36951171380, 40926253620, 45507551540, 0, 0, 0, 0,
  0, 27793175061, 32373936741, 36951171861, 40926057285, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36409987366, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393918567, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43827406456,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 2587121185, 2808431393, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2808418868, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group32_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486183, group32_pathWords53, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group32_pathWords53.checked 22299605486183 = true from checked_of_cells (cells := group32_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w76, some w3002, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w630, some w746, some w67, none, none, none, none, none, some w4, none, some w547,
  none, some w154, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1707,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w1706, some w85, some w142,
  none, none, none, none, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w3847, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w7382, some w583, some w919, none, none, none, none, none, none,
  some w1283, some w471, some w11491, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, some w772, some w2663, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2433, some w5227,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group32_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591218950945, 654885279265,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591218946340, 654885070420, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218742085, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951171381, 40930316869, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36409779286, 40930333734, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735892361
]⟩

private def group32_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486391, group32_pathWords54, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group32_pathWords54.checked 22299605486391 = true from checked_of_cells (cells := group32_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w147, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w10440, some w19772, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, some w19771, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w1310, some w14, none, some w1690, some w837,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w7932, some w10277, some w1132,
  none, none, none, none, some w2073, none, none, some w9330, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, some w10252, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w15248, some w583, some w2304, none, none, none, none, none, none,
  some w479, some w18645, some w6941, none, none, none, none, none, none, none, none, some w662,
  some w4815, none, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215
]
private def group32_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 591218938660, 654885082660, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 654885082150, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17825307185, 23211909921, 0, 32373941329, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36951183666, 40930317634, 45507563826, 0, 0, 0, 0, 21783611811, 0,
  0, 36951183651, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36951183652, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36951171861, 40930316869, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36409791526, 40930320726, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196
]⟩

private def group32_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486167, group32_pathWords55, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords55.checked 22299605486167 = true from checked_of_cells (cells := group32_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w147, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w630, some w746, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, some w1972, some w281, some w1707,
  some w4810, some w141, none, none, some w17, some w51, some w15, some w373, none, some w1706, none, some w142,
  none, none, none, some w1994, some w319, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w3847, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w7382, some w583, some w919, none, none, none, none, none, none,
  some w1283, some w471, some w11491, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5227
]
private def group32_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591218950705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591218946340, 654885070420, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 27793175841, 32373953569, 36951184161,
  40930333729, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36951184146, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951171381, 40930316869, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36409779286, 40930333734, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2808426788
]⟩

private def group32_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605486487, group32_pathWords56, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group32_pathWords56.checked 22299605486487 = true from checked_of_cells (cells := group32_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w147, some w13412, some w11, none, none,
  none, some w2, none, none, some w1117, none, some w11740, none, none, none, none, none,
  some w1252, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w6213, none, none, none, none, none, none, some w4, some w3561, some w11727,
  some w19773, some w1177, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w837,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w13002, none, none,
  none, none, none, some w2741, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w13058, some w18907, some w1506, none, none, none, none,
  none, some w87, some w21, some w13057, some w583, some w1676, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2660, some w4317, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4755
]
private def group32_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 591218950705, 654885143905,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  654885086530, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 654885131860, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 591218684485, 654885085765, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36951184417,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36409795906, 0, 0, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36951167780, 40930317860, 45507547940, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2275611205, 2557874757, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973816
]⟩

private def group32_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605487127, group32_pathWords57, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group32_pathWords57.checked 22299605487127 = true from checked_of_cells (cells := group32_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w76, some w388, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w281, some w1707,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1706, some w85, some w142,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2544, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w8562, some w160, some w475, none, none, none, none, none, none,
  some w96, some w471, some w1068, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  some w12502, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3258, none, none, some w1476, none, none,
  none, none, none, none, none, none, none, some w2429
]
private def group32_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591218950945, 654885409825,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32373953569, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951175460, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951175749, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36409779286, 40930321494, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 1450849313, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450848548, 0, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901
]⟩

private def group32_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605488439, group32_pathWords58, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords58.checked 22299605488439 = true from checked_of_cells (cells := group32_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w19722, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w1028, some w9478, some w50, none, none, none, some w476,
  none, none, none, some w1135, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w6567, some w19774, some w580, none, none, none, none, none, some w31, none, some w8055,
  none, some w374, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w7933,
  some w11492, some w1037, none, none, none, some w51, some w15, none, some w1270, some w11427, some w124, some w88,
  none, none, none, none, none, none, none, some w2297, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w11458, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w7383, some w564, some w897, none, none, none, none, none, none,
  some w159, some w1551, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3129, none, none,
  none, some w24497, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379
]
private def group32_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591218812225, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591218950450,
  654885409810, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591218942740, 654885409300, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591218811205, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36951183921,
  40930338081, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36410119186, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36951183891, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36951175700, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36951175461, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409840726, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164419858, 0, 0,
  0, 2309448466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276
]⟩

private def group32_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605488271, group32_pathWords59, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group32_pathWords59.checked 22299605488271 = true from checked_of_cells (cells := group32_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w2460, some w388, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w281, some w1707,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1706, some w3067, some w142,
  none, none, none, some w522, none, none, none, some w2297, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w2544, some w162, some w165, none, none, none, none,
  none, some w146, some w21, some w7383, some w160, some w897, none, none, none, none, none, none,
  some w159, some w471, some w2125, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476
]
private def group32_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591218824225, 654885409825,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373953569, 36951184161,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36951184146, 40930338114, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36951175460, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36951175461, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36409779286, 40930316886, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876
]⟩

private def group32_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605488535, group32_pathWords60, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords60.checked 22299605488535 = true from checked_of_cells (cells := group32_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w147, some w388, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w3878, some w746, some w801, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w1673, some w3162,
  some w11492, some w41, none, none, some w17, some w51, some w15, none, some w254, none, some w3067, none,
  none, none, none, some w1994, some w319, none, none, some w2297, some w16, some w176, none, none,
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
  none, some w1231
]
private def group32_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591218950705, 654885409825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591218807380, 654885070420, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32373957921, 36410119201,
  40930338081, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40930338114, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 36951183891, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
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
  0, 2735892361
]⟩

private def group32_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605490327, group32_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group32_pathWords61.checked 22299605490327 = true from checked_of_cells (cells := group32_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w2460, some w388, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  some w72, some w630, some w746, some w67, none, none, none, none, none, some w4, none, some w118,
  none, some w18, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w281, some w1707,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1706, some w3067, some w142,
  none, none, none, none, some w319, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w2544, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w7382, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w471, some w11491, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w996,
  none, none, none, some w5495, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w1442, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group32_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 591218824225, 654885409825,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591218946340, 654885070420, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591218807365, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32373953569, 36951184161,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36951184146, 40930338114, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36951175460, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36951171381, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36409779286, 40930333734, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164419873, 0, 0, 0,
  2309448481, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2557882660, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group32_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605490455, group32_pathWords62, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group32_pathWords62.checked 22299605490455 = true from checked_of_cells (cells := group32_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group32_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w76, none, some w13, none, none,
  none, some w2, none, none, none, some w75, none, some w12, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, some w630, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w9468, some w126, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w448, some w281, some w1707,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, none, some w1706, some w85, some w142,
  none, none, none, none, none, some w277, none, some w1159, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w3847, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w10249, some w583, some w1100, none, none, none, none, none, none,
  some w96, some w10250, some w1068, some w1195, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17586
]
private def group32_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 591218950945, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 591218950930,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591218946340, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591214490710, 654885069910, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793175585, 32373953569, 36951184161,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36951184146, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36951184164, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36950905669, 40930316869, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36950905686, 40930321494, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309432150
]⟩

private def group32_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299605549879, group32_pathWords63, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group32_pathWords63.checked 22299605549879 = true from checked_of_cells (cells := group32_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch80 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group32_seed0, group32_seed1, group32_seed2, group32_seed3, group32_seed4, group32_seed5, group32_seed6, group32_seed7, group32_seed8, group32_seed9, group32_seed10, group32_seed11, group32_seed12, group32_seed13, group32_seed14, group32_seed15, group32_seed16, group32_seed17, group32_seed18, group32_seed19, group32_seed20, group32_seed21, group32_seed22, group32_seed23, group32_seed24, group32_seed25, group32_seed26, group32_seed27, group32_seed28, group32_seed29, group32_seed30, group32_seed31, group32_seed32, group32_seed33, group32_seed34, group32_seed35, group32_seed36, group32_seed37, group32_seed38, group32_seed39, group32_seed40, group32_seed41, group32_seed42, group32_seed43, group32_seed44, group32_seed45, group32_seed46, group32_seed47, group32_seed48, group32_seed49, group32_seed50, group32_seed51, group32_seed52, group32_seed53, group32_seed54, group32_seed55, group32_seed56, group32_seed57, group32_seed58, group32_seed59, group32_seed60, group32_seed61, group32_seed62, group32_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
