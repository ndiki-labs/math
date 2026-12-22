module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment001


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group3_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w3735, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w2803, some w14, some w483, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, none,
  none, none, none, some w678, some w5243, none, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w6487, some w6516, none, none, none, none,
  none, some w1479, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w1502, some w23, none, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, some w6846, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w11210,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25082
]
private def group3_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18625370673, 23211909921, 27181750833, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 38976124500, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 1982372401,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2836604500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736357991
]⟩

private def group3_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831604759, group3_pathWords0, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group3_pathWords0.checked 17901831604759 = true from checked_of_cells (cells := group3_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30301, none, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w31012, none, some w62, some w3735, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1519, some w14, some w483, some w2539, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w6468, none, none, none,
  none, none, none, some w678, some w7311, none, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, some w6487, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29701,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, some w17409, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group3_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456089745, 0, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515959830100, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18626549793, 23211909921, 27181750833, 31763610257, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 0, 0, 0, 0, 0, 18630611235, 22583805795, 0,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 38976124500, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45385929768,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 1983551521,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group3_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831606807, group3_pathWords1, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group3_pathWords1.checked 17901831606807 = true from checked_of_cells (cells := group3_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w845, some w624, some w1044, some w527, some w50, none, none, none, some w3699,
  none, some w11662, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w15719, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w683, some w15, some w1224, some w2444, none, some w124, some w88,
  none, none, none, some w134, some w7858, some w2746, some w18431, some w8534, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w3549, none, none, none, none,
  none, some w992, some w86, some w958, some w4177, some w5583, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7761, none, none, some w312,
  some w17419, none, none, none, none, none, none, none, none, some w17351, some w17418, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775
]
private def group3_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 581519383090,
  662251595650, 728121033010, 0, 0, 0, 298089322915, 0, 434890090915, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700758512665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630611250, 23211909906, 27180378498, 31763569202,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211415971, 27180632355,
  31763568675, 36344961315, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41392042309, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632066, 0, 0, 1737073426,
  1985223042, 0, 0, 0, 0, 0, 0, 0, 0,
  1698789411, 1985222947, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382
]⟩

private def group3_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902368506383, group3_pathWords2, 3, [1, 2, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords2.checked 17902368506383 = true from checked_of_cells (cells := group3_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w1103, none, none, none, some w3699,
  none, some w30554, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w11704, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w1987, some w794, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w483, some w2539, none,
  some w79, some w41, none, none, some w12774, some w683, some w15, none, none, none, some w1694, none,
  none, none, none, some w678, some w7858, none, some w7882, some w13008, some w16, some w13214, none, none,
  none, none, some w1320, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w1479, some w21, some w12977, some w5570, some w1241, none, none, none, none, none, none,
  some w1502, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w3413,
  none, none, none, none, none, none, none, none, none, some w11575, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, some w2658, none, some w3265, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 434907847075, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580250707030, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27181750833, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 15721784642, 18630611250, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611235, 23211415971, 0,
  31763630355, 36800189475, 40926265875, 45390124067, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36265669189, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 2266178646, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831635479, group3_pathWords3, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group3_pathWords3.checked 17901831635479 = true from checked_of_cells (cells := group3_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, some w3699,
  none, some w30567, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w3735, none, none, none, none, none, some w4, none, some w127,
  none, some w32512, none, none, none, none, none, none, some w5, none, some w260, some w32765,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w202, some w483, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w203, some w4774, none, none, none, none,
  none, none, none, some w678, some w26467, some w4335, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, some w6487, some w326, none, none, none, none,
  none, some w1479, some w21, some w9299, some w1922, some w29696, none, none, none, none, none, none,
  some w1502, some w23, some w28251, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w9992, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, none, none, some w3265, none, none, none, none,
  none, none, none, none, none, some w25081
]
private def group3_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 434991405475, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700507637605, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726170891350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22675039009, 27181750833, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 23207250195, 27186991395,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390606149, 45385680709, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38976123990, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1948817969,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 0, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736357959
]⟩

private def group3_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831864855, group3_pathWords4, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group3_pathWords4.checked 17901831864855 = true from checked_of_cells (cells := group3_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w3735, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w32511,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w302, some w4339, some w10207,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1502, some w23, none, some w7972, none, none, none, none, none, none, none, some w286,
  none, some w29188, none, none, none, none, none, none, none, none, none, some w9391,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w17420, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, some w11125, none, some w3265, none, none, none, none,
  none, none, none, some w24345, none, some w25461, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group3_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700507637110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27238441761, 31476718129, 36327013009,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 43781727319, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985226897,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 2299733078, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 2299733079, 0, 2836603991,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group3_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901832126999, group3_pathWords5, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords5.checked 17901832126999 = true from checked_of_cells (cells := group3_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w15738, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w6119, some w7363,
  some w1727, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, some w15440,
  none, none, none, some w6888, none, none, some w7341, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, none, some w15255, some w15441, none, none, none, none,
  none, some w146, some w21, none, none, some w6525, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w13192, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, none, none, some w3964, none, none, none, some w1498, none, none,
  none, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2662
]
private def group3_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 726177113380, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31763609745, 36344838801,
  41398265121, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 45386069586, 0, 0, 0, 17807411475, 0, 0,
  31763601795, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 0, 38982346020, 45386069588, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45384697701, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951321, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  0, 0, 2743559457, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2743559460
]⟩

private def group3_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835797143, group3_pathWords6, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords6.checked 17901835797143 = true from checked_of_cells (cells := group3_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w32758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18053, some w291, some w14, some w4777, some w281, some w1421,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, some w4361, some w142,
  none, none, none, some w134, none, some w8495, some w7341, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w27194, some w15181, some w162, some w365, none, none, none, none,
  none, some w1479, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w1502, some w23, some w28243, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group3_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726155999350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15156462225, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 38982346050, 45507564306, 0, 0, 0, 18630611475, 0, 27792581715,
  31763601795, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31762977060, 36344895780, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38961231990, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group3_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902372668183, group3_pathWords7, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group3_pathWords7.checked 17902372668183 = true from checked_of_cells (cells := group3_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w3203, none, none, none, none, none, some w4, none, none,
  none, some w11765, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w6119, none,
  some w79, some w283, none, none, some w1268, some w683, some w15, none, none, none, some w4361, none,
  none, none, none, some w678, some w5243, none, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w5277, some w11595, none, none, none, none,
  none, some w1479, some w21, none, some w11461, some w6525, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w9976, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w11210,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group3_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726177112645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763609745, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 38960395860, 45386069540, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38982345285, 45384697701, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1411807281, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2836604500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group3_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901835799063, group3_pathWords8, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords8.checked 17901835799063 = true from checked_of_cells (cells := group3_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18053, some w291, some w14, none, some w4345, some w188,
  some w79, some w1404, none, none, some w1268, some w683, some w15, none, some w6468, none, some w4361, none,
  none, none, none, some w134, some w7311, none, some w6919, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w1643, some w5264, some w1849, some w165, none, none, none, none,
  none, some w1479, some w21, some w27741, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w11594,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12568, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17598, some w11211, none, none, none, none, none, none, none, none,
  none, some w14772
]
private def group3_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15156462225, 18630611505, 23211909921, 0, 32365631025, 36946990113,
  40926265905, 45503370273, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 38982346050, 0, 0, 0, 0, 18630611475, 22583805795, 0,
  32364447075, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32365426260, 36343288100, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36342698565, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384750648,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271455521, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077688,
  2837730872, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322265
]⟩

private def group3_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902372672023, group3_pathWords9, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords9.checked 17902372672023 = true from checked_of_cells (cells := group3_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w3203, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w19915,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w202, some w2075, some w6119, none,
  some w79, some w283, none, none, some w1268, some w683, some w203, some w4774, none, none, some w4361, none,
  none, none, none, some w678, some w18201, some w4335, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, some w5277, some w15441, none, none, none, none,
  none, some w1479, some w21, some w9299, some w2392, some w29682, none, none, none, none, none, none,
  some w1502, some w23, some w18787, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group3_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726155162710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22675039009, 27186993713, 31763609745, 0,
  40926265905, 43896951841, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 38982346050, 0, 0, 0, 0, 18630611235, 23207221635, 27186991395,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 38960395860, 45386069588, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 40853718885, 45384697669, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38960395350, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group3_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901836059159, group3_pathWords10, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords10.checked 17901836059159 = true from checked_of_cells (cells := group3_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w3203, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w6119, some w10207,
  some w2343, some w283, none, none, some w1268, some w273, some w15, some w303, none, none, some w4361, some w29703,
  none, none, none, some w678, none, some w26828, some w7341, some w12982, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w5277, some w15441, none, none, none, none,
  none, some w1479, some w21, none, none, some w6525, none, none, none, none, none, none,
  some w1502, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w9391,
  none, none, none, none, none, none, none, none, none, some w29366, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17600, some w2018, none, none, none, none, none, none, none, none,
  none, some w4125
]
private def group3_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 726155163220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763609745, 36327013009,
  41398260769, 43896951841, 0, 0, 13313205570, 18648507154, 23211909906, 27238441746, 0,
  0, 38982346050, 45386069314, 0, 0, 0, 18630611235, 0, 27737069955,
  31763601795, 36327004579, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 38960395860, 45386069588, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 45384697701, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896881689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435990904,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067913
]⟩

private def group3_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901836321303, group3_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords11.checked 17901836321303 = true from checked_of_cells (cells := group3_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, some w1472, none, some w13, none, none,
  none, some w2, some w10386, none, some w131, some w1559, none, some w12, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, some w27779,
  some w80, some w41, none, none, some w1898, some w683, some w15, some w258, some w4151, some w27778, some w85, some w204,
  none, none, none, some w134, some w26482, some w8493, some w1742, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, some w11459, some w734, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14581, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7267, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 371384887570, 0, 508224447250, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 36344967825,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211909906, 27188110098, 31763704082,
  36344967570, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211550995, 27787401635,
  31764025875, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38975866725, 43774150501, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985251602, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299676007, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902381056567, group3_pathWords12, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords12.checked 17902381056567 = true from checked_of_cells (cells := group3_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w182, some w132, some w1328, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, some w1103, none, none, none, none,
  some w5881, some w19467, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w19863, none, none, none, none, none, none, some w5, none, some w1513, some w4865,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w1494, some w19916, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18032, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w258, some w7343, none, none, none,
  none, none, none, some w678, some w18198, some w6110, some w5540, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, some w7914, some w343, some w8616, none, none, none, none,
  none, some w1479, some w21, some w284, some w2080, some w7973, none, none, none, none, none, none,
  some w1502, some w23, some w18791, some w3547, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w18790, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, none, none, some w3265, none, none, none, none,
  none, none, none, none, none, some w25083
]
private def group3_pathWords13 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 434906896945, 508224447265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 435007134115, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700507760485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726170821960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13545851025, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27188110098, 31764025650,
  0, 0, 0, 0, 0, 0, 18630611235, 23205284115, 27181680915,
  31764025635, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36795741780, 41390601812, 45385676372, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 41390602309, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38976062550, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38976054600, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 0, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736358439
]⟩

private def group3_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901844251159, group3_pathWords13, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords13.checked 17901844251159 = true from checked_of_cells (cells := group3_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w1328, none, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w1103, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  some w196, some w19871, none, none, none, none, none, none, some w5, none, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w202, some w245, some w1344, none,
  some w79, some w41, none, none, some w1268, some w683, some w203, some w258, some w7343, none, none, none,
  none, none, none, some w678, some w26470, some w4335, some w5540, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, some w9299, some w896, some w5289, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w9379, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24513, some w25087, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group3_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700643297125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 22675039009, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22675038994, 27188110098, 31764025650,
  0, 0, 0, 0, 0, 0, 18630611235, 23207645475, 27186991395,
  31764025635, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2435991397, 2736359237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group3_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901844447767, group3_pathWords14, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group3_pathWords14.checked 17901844447767 = true from checked_of_cells (cells := group3_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, some w443, none, none, none,
  some w26, some w2, some w9418, none, some w131, some w1044, some w527, some w50, none, none, none, some w3699,
  none, none, some w15580, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w3735, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w15719, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  none, some w1204, none, none, none, some w683, some w15, some w258, some w7343, none, some w124, some w88,
  none, none, none, some w678, some w7858, some w26730, some w5540, some w7910, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w6487, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w6964, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, some w2065, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w17599, none,
  none, none, none, none, none, none, none, none, some w7808
]
private def group3_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 371384752690, 0, 508224447250, 581519383090,
  662251595650, 728121033010, 0, 0, 0, 298089322915, 0, 0, 508223953315,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700758512665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  0, 43797407041, 0, 0, 0, 18630611250, 23211909906, 27188110098, 31764025650,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611235, 23211415971, 27187616163,
  31764025635, 36344961443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 1418306322, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2435348052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837
]⟩

private def group3_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901848379919, group3_pathWords15, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords15.checked 17901848379919 = true from checked_of_cells (cells := group3_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w15535, none, some w132, some w1328, none, some w11, none, none,
  none, some w2, none, none, some w131, none, none, some w1103, none, none, none, some w3699,
  some w5881, none, some w15580, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w3735, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w245, some w1344, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, some w258, some w7343, none, none, none,
  none, none, none, some w678, some w7858, some w8493, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, none, none, some w6487, some w326, none, none, none, none,
  none, some w1479, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w1502, some w23, some w1623, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, some w25080
]
private def group3_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384793745, 0, 508224447265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 371384785315, 0, 508223953315,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 27188110098, 31764025650,
  0, 0, 0, 0, 0, 0, 18630611235, 23211415971, 27787401635,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390605398, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736357957
]⟩

private def group3_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901848379927, group3_pathWords16, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords16.checked 17901848379927 = true from checked_of_cells (cells := group3_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w11676, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w26864, some w275, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, none, some w8601,
  none, none, none, some w6888, none, some w26863, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w406, some w8508, none, none, some w1746, none, none, none, none,
  none, some w146, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w29693, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11209
]
private def group3_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617341585, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27788458641, 31768290081, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 0, 27788450211,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45385668726, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 0, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836603992
]⟩

private def group3_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901860962967, group3_pathWords17, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords17.checked 17901860962967 = true from checked_of_cells (cells := group3_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, some w30712,
  some w112, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w291, some w14, some w10153, some w275, some w1421,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w26865, some w289, some w5266, none, some w142,
  none, none, none, some w134, none, some w26868, some w2333, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w7881, some w15181, some w162, some w365, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w10255, some w10341, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, some w2067, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11209
]
private def group3_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444616839460,
  508292641060, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630611505, 23211909921, 27788552481, 31768290081, 36344932641,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27788552466, 31768290066,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27788585235,
  31763601827, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31763108132, 36344895780, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975854710, 45400414326, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  2309182497, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836603992
]⟩

private def group3_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902397834007, group3_pathWords18, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords18.checked 17902397834007 = true from checked_of_cells (cells := group3_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w11676, some w1543, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w30223,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w461, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, some w32514, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w10116, some w14, some w5803, some w275, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, none, none,
  none, none, none, some w678, some w5243, none, some w27160, none, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, some w266, some w28250, some w29192, none, none, none, none,
  none, some w1479, some w21, none, some w4610, some w1203, none, none, none, none, none, none,
  some w1502, some w23, some w10255, some w29190, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w6051, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w3265, none, none, none, none,
  none, none, none, none, none, some w11231
]
private def group3_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444617341585, 507415927345, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298624096675, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507832935, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17823210033, 23211909921, 26379590193, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611235, 22588918035, 0,
  31713495315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 36946650708, 38975993940, 43781740068, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 41390598021, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975854710, 43781739558, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1985518129,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844082791
]⟩

private def group3_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901860964887, group3_pathWords19, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords19.checked 17901860964887 = true from checked_of_cells (cells := group3_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w11676, some w59, some w1328, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w461, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w31036, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w31279, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w32593, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w2806, some w275, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, some w28255, none,
  none, none, none, some w678, some w7311, none, some w6919, none, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, some w27592, some w28239, some w2550, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w27581, some w10255, some w2303, none, none, none, none, none, none, none, some w1467,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5793
]
private def group3_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617341585, 517983327265, 581519424145, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 516807563830, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 572339626855, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701816455705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 26752865313, 31768290081, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 38980257090, 0, 0, 0, 0, 18630611235, 22583805795, 0,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 35806417188, 38960265300, 45505458468, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 35771226678, 38975854710, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844091172
]⟩

private def group3_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901860966935, group3_pathWords20, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords20.checked 17901860966935 = true from checked_of_cells (cells := group3_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w3185, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w32515, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w26774, some w275, some w27596,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, none, some w29193,
  none, none, none, some w26132, none, some w26798, some w2333, some w27595, some w16, some w2682, none, none,
  none, none, some w1320, some w406, some w8508, some w7914, some w343, some w8616, none, none, none, none,
  none, some w1479, some w21, some w284, none, some w7973, none, none, none, none, none, none,
  some w1502, some w23, some w6498, some w29695, none, none, none, none, none, none, none, some w1467,
  some w35, some w29191, none, none, none, none, none, none, none, none, some w2897, some w29694,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, some w751, none, some w14845, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24344, none, some w12732,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11209
]
private def group3_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 442991417905, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 700507842340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 27253684881, 31768290081, 35810065041,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 0, 43781740146, 0, 0, 0, 17840834835, 0, 27686963475,
  31763601827, 35810056611, 40926265875, 45505475091, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 36795741780, 41390601812, 45385676372, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390602326, 45385676886, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 43781739559, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45385676376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  2271560241, 0, 2844092193, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299688532, 0, 2844092196, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836603992
]⟩

private def group3_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901861028375, group3_pathWords21, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords21.checked 17901861028375 = true from checked_of_cells (cells := group3_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w1328, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, some w1103, none, none, none, none,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w559, some w3885,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, some w32764, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25920, some w6097, some w202, some w7326, some w2254, none,
  some w79, some w41, none, none, some w1268, some w18137, some w203, some w18319, some w2253, none, none, none,
  none, none, none, some w18136, some w11297, some w18318, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, some w9299, some w896, some w5289, none, none, none, none, none, none,
  some w1502, some w23, some w28249, some w9379, none, none, none, none, none, none, none, some w1467,
  some w35, some w19091, none, none, none, none, none, none, none, none, some w28248, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, some w1411, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7781, none, none,
  none, some w5792, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group3_pathWords22 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726170629720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13496637585, 19165387313, 22675039009, 27721767473, 31231419169, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 19165385010, 22675038994, 27721765170, 31231419154,
  0, 0, 0, 0, 0, 0, 19165384995, 23207221667, 27721765155,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975862870, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 43790206279, 0,
  0, 0, 0, 0, 0, 0, 0, 38975862360, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 1703519009, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1736786451, 0, 0, 0, 2844082707, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group3_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901861224983, group3_pathWords22, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords22.checked 17901861224983 = true from checked_of_cells (cells := group3_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w11676, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, some w6984, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w62, some w3735, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w7504,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w483, some w275, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w289, none, none, none,
  none, none, none, some w678, some w7858, none, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w406, some w8508, none, some w6487, some w326, none, none, none, none,
  none, some w1479, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w1502, some w23, some w10255, some w7972, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w6051, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, none, none, some w3265, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617341585, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 444617333155, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249698900, 726170891860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726170622070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27181750833, 31768290081, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611235, 23211415971, 0,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27256303908, 31768253220, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 38975854710, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1985518129,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 0, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901865157143, group3_pathWords23, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords23.checked 17901865157143 = true from checked_of_cells (cells := group3_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w431, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1644, some w1286,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1763, some w1387, none, some w85, some w204,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w266, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w1182, some w2989, none, none, none, none, none, none,
  some w8522, some w23, none, none, none, none, none, none, none, none, none, some w9318,
  some w35, some w187, none, none, none, none, none, none, none, none, some w9358, some w29769,
  none, none, none, none, none, none, none, none, none, some w9386, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  some w1106, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, some w17821
]
private def group3_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373949729, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650708, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926057285, 43914846789, 0, 0, 0,
  0, 0, 0, 32373949734, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946858599, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41393923704, 45420455544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827488649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 1450742561, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677925
]⟩

private def group3_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632716983, group3_pathWords24, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group3_pathWords24.checked 17902632716983 = true from checked_of_cells (cells := group3_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w1387, none, some w85, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  some w1106, none, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w5226,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group3_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373949794,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 1450742561, 0, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group3_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717111, group3_pathWords25, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group3_pathWords25.checked 17902632717111 = true from checked_of_cells (cells := group3_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w2905, some w3862, some w3, none, some w529, some w634, none, none, some w15727, none, none,
  some w26, some w2, some w698, some w477, some w793, none, none, some w579, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w3079,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w4210, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, some w11771, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w1972, some w2751, some w1067,
  some w4603, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w1273, some w124, some w142,
  none, none, none, some w4984, some w3824, none, none, none, some w4368, some w176, none, none,
  none, none, some w656, some w82, some w8524, some w4165, some w684, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w12938, some w3843, none, none, none, none, none, none, none, none, none, some w13012,
  some w4817, some w11600, none, none, none, none, none, none, none, none, some w13072, some w3685,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, none,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, some w2207
]
private def group3_pathWords26 : PathTable 10 := ⟨#[
  0, 165232129345, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  702637548865, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690813460,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726742935160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27793175841, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17487526035, 22567876755, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373953044, 36946928148, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32366739750, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36831498855, 41394901607, 45421433447, 0,
  0, 0, 0, 0, 0, 0, 0, 39548167800, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 0, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222770
]⟩

private def group3_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717199, group3_pathWords26, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords26.checked 17902632717199 = true from checked_of_cells (cells := group3_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, none,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, some w2426, none, none, none, none,
  none, none, none, none, none, some w9114
]
private def group3_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 0,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 1737044260, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044261
]⟩

private def group3_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717207, group3_pathWords27, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords27.checked 17902632717207 = true from checked_of_cells (cells := group3_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, some w15727, none, none,
  some w26, some w2, some w730, some w600, some w793, none, none, some w579, none, none, none, some w5055,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w8039, none, none, some w3888, none, none, none, none, none, some w31, some w9441, none,
  none, some w4210, none, none, none, none, none, none, some w6993, none, none, none,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, some w19933, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, some w1067,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1270, some w1273, some w124, some w88,
  none, none, none, some w26157, some w3824, none, none, none, some w4368, some w176, none, none,
  none, none, some w656, some w82, some w11385, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w8519, some w9316, some w1288, some w19127, none, none, none, none, none, none,
  some w18482, some w6931, none, none, none, none, none, none, none, none, none, some w18669,
  some w6945, some w19224, none, none, none, none, none, none, none, none, some w18811, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, none, some w7287, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group3_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  702637548865, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 296913176995, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 726693844600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 36946732353,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18557073555, 22567876755, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373941780, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946731333, 40926064965, 43914846501, 0, 0, 0,
  0, 0, 0, 32366547990, 36946727958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828430695, 41391833447, 45418365287, 0,
  0, 0, 0, 0, 0, 0, 0, 39499077240, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2744677906, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group3_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632717967, group3_pathWords28, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords28.checked 17902632717967 = true from checked_of_cells (cells := group3_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w730, some w477, some w19591, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w9441, none,
  none, some w4210, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, some w11771, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w12759, some w130, some w116, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w18735, some w124, some w142,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w15113, some w4165, some w684, some w6522, none, none, none, none,
  none, some w773, some w86, some w9316, some w1288, some w919, none, none, none, none, none, none,
  some w7894, some w3843, none, none, none, none, none, none, none, none, none, some w10240,
  some w4817, some w11600, none, none, none, none, none, none, none, none, some w10296, some w19226,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w1840, none,
  none, none, none, some w7287, none, none, none, none, some w23654, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7302
]
private def group3_pathWords29 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 517983256930, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 0, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726742935160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326979905, 15729124673, 18630611745, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946919778, 40926265650, 45507564306, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366748180, 36946928148, 40926261780, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946731333, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953558, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946919783, 41394901607, 45421433447, 0,
  0, 0, 0, 0, 0, 0, 0, 41394902648, 45421434488,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1450742546, 0,
  0, 0, 0, 2744677906, 0, 0, 0, 0, 1410758803,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221749
]⟩

private def group3_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632718095, group3_pathWords29, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords29.checked 17902632718095 = true from checked_of_cells (cells := group3_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w59, none, none, some w117, none, none,
  some w26, some w2, some w285, some w600, some w422, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  some w2692, none, none, some w3888, none, none, none, none, none, some w2997, none, none,
  none, some w10482, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, some w15743, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1313, some w188,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w3159, some w607, some w124, some w88,
  none, none, none, some w4984, none, none, none, none, some w16, some w176, none, none,
  none, none, some w656, some w82, some w12939, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w5261, none, some w13110, some w897, none, none, none, none, none, none,
  some w159, some w5836, none, none, none, none, none, none, none, none, none, some w200,
  some w6499, some w19218, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group3_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 517983327265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 728120890405, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 726675904120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32366809620, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 40926123045, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 45417244007, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group3_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632719007, group3_pathWords30, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords30.checked 17902632719007 = true from checked_of_cells (cells := group3_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w59, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1313, some w188,
  some w80, some w3073, none, none, some w17, some w121, some w15, some w1763, some w254, none, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, none, some w1554, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, none, none, none, none, some w244, none, none, none, some w2959, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group3_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366810145, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 32373957954,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 0, 40926257460, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164413234, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group3_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632719031, group3_pathWords31, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords31.checked 17902632719031 = true from checked_of_cells (cells := group3_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, none, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w1313, some w188,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w3836, none, some w7943, some w6523,
  none, none, none, some w9203, none, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w27349, some w6933, some w1225, some w165, none, none, none, none,
  none, some w400, some w21, none, some w160, some w2766, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2525,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, some w25525
]
private def group3_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 0, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373957906,
  0, 40926123330, 43914847506, 0, 0, 0, 17739184275, 0, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32366809380, 36946989348, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1164413233, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2838909220
]⟩

private def group3_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632718935, group3_pathWords32, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords32.checked 17902632718935 = true from checked_of_cells (cells := group3_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group3_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group3_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632719159, group3_pathWords33, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group3_pathWords33.checked 17902632719159 = true from checked_of_cells (cells := group3_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w13352, none, none, some w3333, none, none,
  some w26, some w2, some w698, some w600, some w422, none, none, some w579, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w2692, none, none, some w3888, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, some w19929, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1673, some w15233,
  some w6150, some w5863, none, none, some w613, some w121, some w15, some w5811, some w3159, some w607, some w124, some w88,
  none, none, none, some w4984, some w3824, none, none, none, some w4368, some w176, none, none,
  none, none, some w656, some w82, some w12939, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w3540, some w564, some w897, none, none, none, none, none, none,
  some w27346, some w5837, none, none, none, none, none, none, none, none, none, some w27919,
  some w7407, some w29758, none, none, none, none, none, none, none, none, some w28307, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group3_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983315265, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 726676088440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373957921, 36946978113,
  40926127425, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17487526035, 22567876755, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32366809620, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946977093, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32366478630, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827320935, 41390723687, 45417255527, 0,
  0, 0, 0, 0, 0, 0, 0, 39481321080, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group3_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632721039, group3_pathWords34, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords34.checked 17902632721039 = true from checked_of_cells (cells := group3_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w266, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group3_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36946650708, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group3_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632721047, group3_pathWords35, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords35.checked 17902632721047 = true from checked_of_cells (cells := group3_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w422, none, none, some w2472, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, some w11771, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w12759, some w130, some w116, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w607, some w3410, some w142,
  none, none, none, some w1173, some w3824, none, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w3401, some w4165, some w684, some w546, none, none, none, none,
  none, some w773, some w86, some w3540, some w564, some w919, none, none, none, none, none, none,
  some w12938, some w3843, none, none, none, none, none, none, none, none, none, some w13012,
  some w4817, some w11600, none, none, none, none, none, none, none, none, some w13072, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, some w312,
  some w14599, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9990, some w10003, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group3_pathWords36 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517983327250, 0,
  0, 728120906770, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 726742935160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326979905, 15729124673, 18630611745, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 17488644515, 22567876755, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373957140, 36946928148, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946977093, 40926126405, 45507551541, 0, 0, 0,
  0, 0, 0, 32366739750, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36831498855, 41394901607, 45421433447, 0,
  0, 0, 0, 0, 0, 0, 0, 39548167800, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 1737073426,
  2022921234, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044293, 2022908229, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group3_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632721167, group3_pathWords36, 3, [1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords36.checked 17902632721167 = true from checked_of_cells (cells := group3_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group3_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group3_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632721175, group3_pathWords37, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group3_pathWords37.checked 17902632721175 = true from checked_of_cells (cells := group3_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  some w26, some w2, some w136, none, some w422, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1249, some w1313, some w188,
  some w79, some w41, none, none, some w613, some w121, some w1412, some w1035, some w3159, some w607, some w124, some w88,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, some w2339, some w564, some w1274, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1768, some w10345,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3264
]
private def group3_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517983327250, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175105, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 22657143570, 27793174850, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946711653, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744677957
]⟩

private def group3_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632727071, group3_pathWords38, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group3_pathWords38.checked 17902632727071 = true from checked_of_cells (cells := group3_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w448, some w1313, some w188,
  some w80, some w1275, none, none, some w17, some w121, some w1412, none, some w254, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, some w1840, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group3_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175585, 32366810145, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group3_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632727095, group3_pathWords39, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords39.checked 17902632727095 = true from checked_of_cells (cells := group3_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w801, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1541, some w4599, some w2214, some w165, none, none, none, none,
  none, some w146, some w11388, some w871, some w160, some w897, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w10343, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group3_pathWords40 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36946650468, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373957669, 36946650213, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group3_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632727191, group3_pathWords40, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group3_pathWords40.checked 17902632727191 = true from checked_of_cells (cells := group3_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2813, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, some w17462, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, some w515, none, none, none,
  none, none, none, none, none, none, some w3378
]
private def group3_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 2022925345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389
]⟩

private def group3_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632729111, group3_pathWords41, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords41.checked 17902632729111 = true from checked_of_cells (cells := group3_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, some w1575,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, none, some w1199, some w85, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w250, none, some w11212, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group3_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 36946929441,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 0, 0,
  2271560481, 0, 2838849313, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2838849316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839928
]⟩

private def group3_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632780599, group3_pathWords42, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group3_pathWords42.checked 17902632780599 = true from checked_of_cells (cells := group3_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5819, some w1286,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w343, some w1196, none, none, none, none,
  none, some w191, some w21, some w284, some w1182, some w2989, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w5838,
  some w35, some w187, none, none, none, none, none, none, none, none, some w7958, some w15450,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, some w149, none, none, none, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group3_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366679585, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390601812, 45507551540, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 40926057285, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 45420470904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 1737073441, 0,
  0, 0, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group3_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632782391, group3_pathWords43, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group3_pathWords43.checked 17902632782391 = true from checked_of_cells (cells := group3_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w266, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, none, some w2989, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12466,
  some w1106, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, some w2426, none, none, none, none,
  none, none, none, none, none, some w9114
]
private def group3_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650708, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160218929, 1450742561, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 1737044260, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044261
]⟩

private def group3_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632782487, group3_pathWords44, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords44.checked 17902632782487 = true from checked_of_cells (cells := group3_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w59, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1313, some w188,
  some w80, some w3073, none, none, some w17, some w121, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9138, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group3_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366810145, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309187364, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group3_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632784439, group3_pathWords45, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords45.checked 17902632784439 = true from checked_of_cells (cells := group3_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w15775, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w4828, none, none, some w613, some w121, some w15, some w4993, some w3159, some w607, some w124, some w88,
  none, none, none, some w2742, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w10193, some w3163, some w15293, some w546, none, none, none, none,
  none, some w400, some w86, some w10244, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, some w774, some w15407, none, none, none, none, none, none, none, some w11433,
  some w4373, some w10349, none, none, none, none, none, none, none, none, some w11467, some w3173,
  none, none, none, none, none, none, none, none, none, some w11583, none, none,
  none, none, none, none, none, none, none, none, none, some w23357, none, none,
  none, none, none, some w9137, none, some w244, none, none, none, none, none, none,
  none, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25178
]
private def group3_pathWords46 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 728116716820, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373957908, 36946997780, 40921949460, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946997781, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 43914830166, 0, 0,
  0, 0, 0, 0, 0, 36832624935, 41396027687, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 39566185080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43860961161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663303761, 0, 0, 0, 0, 0,
  2309187361, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741310072
]⟩

private def group3_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632784463, group3_pathWords46, 3, [0, 1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group3_pathWords46.checked 17902632784463 = true from checked_of_cells (cells := group3_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w522, none, some w277, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w9324, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12466,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1051
]
private def group3_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36946997844, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160218929, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222244
]⟩

private def group3_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632784535, group3_pathWords47, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords47.checked 17902632784535 = true from checked_of_cells (cells := group3_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, some w730, some w636, some w422, some w549, none, some w579, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w15726, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w4828, none, none, some w613, some w121, some w15, some w4993, some w3159, some w607, some w124, some w88,
  none, none, none, some w14911, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w6124, some w3163, some w3544, some w546, none, none, none, none,
  none, some w773, some w86, some w13014, some w564, some w13222, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w11433,
  some w4373, some w10349, none, none, none, none, none, none, none, none, some w11467, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1840, none,
  none, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4970, none, some w9162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25524
]
private def group3_pathWords48 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 517983327250, 591146538610,
  0, 702637560850, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 702637282900, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18623920275, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366532180, 36946997780, 40921929300, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36832747845, 40926126405, 45422682437, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36832624935, 41396027687, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 39566185080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742546, 0,
  0, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271420741, 0, 2741444933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838893176
]⟩

private def group3_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632785423, group3_pathWords48, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group3_pathWords48.checked 17902632785423 = true from checked_of_cells (cells := group3_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group3_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group3_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632786455, group3_pathWords49, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords49.checked 17902632786455 = true from checked_of_cells (cells := group3_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w797, none, some w721, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w8759, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w448, none, some w13039,
  some w80, some w1275, none, none, some w17, some w121, some w1412, some w1550, none, some w1199, some w85, some w1349,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w7370, some w2545, some w1100, none, none, none, none, none, none,
  some w321, some w23, some w1175, some w7995, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w250, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w8444, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group3_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175585, 0, 36946863905,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 27182930034, 0,
  36946859634, 40926266130, 45507560210, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827199045, 41390601797, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40921805910, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560481, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group3_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632788535, group3_pathWords50, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group3_pathWords50.checked 17902632788535 = true from checked_of_cells (cells := group3_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, none, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, some w1969, none, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w12800, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w7370, some w2545, some w10336, none, none, none, none, none, none,
  some w321, some w2759, none, some w29400, none, none, none, none, none, none, none, some w376,
  some w2896, some w10343, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, some w515, some w2661, none, none,
  none, none, none, none, none, none, some w2282, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10017
]
private def group3_pathWords51 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 27181680945, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18876959139, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36827199045, 41390601797, 43914847269, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 43914831174, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 2023371044, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301699175
]⟩

private def group3_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632788631, group3_pathWords51, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group3_pathWords51.checked 17902632788631 = true from checked_of_cells (cells := group3_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, none, none, none, none, none, none, some w4, some w1244, some w1176,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1969, none, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w1967, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w343, some w13195, none, none, none, none,
  none, some w191, some w21, some w2813, some w2545, some w2989, none, none, none, none, none, none,
  some w321, some w23, none, some w1949, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, some w3508,
  some w1106, none, none, none, none, none, none, none, none, some w7770, some w1840, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916
]
private def group3_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181680945, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18625300899, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390601812, 43914831444, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 41390601797, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 0, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564
]⟩

private def group3_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632790551, group3_pathWords52, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords52.checked 17902632790551 = true from checked_of_cells (cells := group3_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17891
]
private def group3_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2838917701
]⟩

private def group3_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632792599, group3_pathWords53, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords53.checked 17902632792599 = true from checked_of_cells (cells := group3_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1370, none, some w1125, none, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w6208,
  none, none, none, none, none, none, none, none, some w5, none, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, none, some w9305,
  some w80, some w41, none, none, some w17, some w121, some w15, some w26720, none, some w27929, some w85, some w29770,
  none, none, none, none, some w1741, some w8487, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w958, some w18968, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w12441, none, none,
  none, some w149, none, none, none, some w5225, none, none, none, none, none, some w312,
  none, none, none, some w6868, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group3_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434902833265, 0, 591147587185, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591149537125, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 0, 36828370545,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27182860050, 0,
  36830537490, 40926266130, 45420472082, 0, 0, 0, 0, 22583675299, 27181283475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946712421, 41393723237, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 607819889, 0, 0, 0, 1737073441, 0,
  0, 0, 2737067633, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2739234578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group3_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632747575, group3_pathWords54, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords54.checked 17902632747575 = true from checked_of_cells (cells := group3_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w6981,
  none, some w7002, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w10435, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w1464, none, some w9305,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w27930, none, some w29774, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w5877, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29772,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, some w2067, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, some w1476, none, some w8442,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w8461, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17797
]
private def group3_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434774765860,
  0, 591150870820, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591150719350, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27792725025, 0, 36828370545,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36831654180, 0, 45421588772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45421437304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 2271555876, 0, 2740351268, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2844201814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740199800
]⟩

private def group3_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632747799, group3_pathWords55, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords55.checked 17902632747799 = true from checked_of_cells (cells := group3_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, none, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, none, some w32629, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, none, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w11315, none, some w9305,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w8543, some w1694, some w8619,
  none, none, none, some w26164, some w1741, some w8487, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w191, some w21, some w27924, some w6155, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  none, none, none, some w751, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24367, none, some w17820,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group3_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 0, 702637221460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181422705, 0, 36828370545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 18624903315, 22583675299, 27181283475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827521605, 41390924357, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 0, 0, 0,
  2271560241, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301720100, 0, 2744676644, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group3_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632749591, group3_pathWords56, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords56.checked 17902632749591 = true from checked_of_cells (cells := group3_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w845, some w422, some w31677, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w10434, none, some w3573,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w4828, none, none, some w613, some w121, some w15, some w5249, some w3159, some w607, some w124, some w88,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w773, some w86, some w13014, some w564, some w13222, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w9322,
  some w4373, some w10349, none, none, none, none, none, none, none, none, some w10300, some w19227,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w7268, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2329, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10071
]
private def group3_pathWords57 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517983327250, 591151841650,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591147766870, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36832747845, 40926126405, 45422682437, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946990103, 41396027687, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027768, 45422559608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2302039058, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322104
]⟩

private def group3_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632817167, group3_pathWords57, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group3_pathWords57.checked 17902632817167 = true from checked_of_cells (cells := group3_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w59, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w7019,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, some w32826, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w11315, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, some w8543, some w4802, some w8619,
  none, none, none, none, some w1741, some w8487, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w3844, some w4002, some w165, none, none, none, none,
  none, some w191, some w21, some w27935, some w160, some w29778, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w27933,
  some w4614, some w29776, none, none, none, none, none, none, none, none, some w28325, some w6175,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w7269, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24374, none, some w25530,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 517983327265, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 726760956280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181422705, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36827522370, 40920900930, 45417456962, 0, 0, 0, 0, 22583675299, 27181283475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36832744005, 40926122565, 45422678597, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36832625175, 41396027927, 45422559767, 0,
  0, 0, 0, 0, 0, 0, 0, 39566188920, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2302039073, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302046500, 0, 2838917412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632751639, group3_pathWords58, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords58.checked 17902632751639 = true from checked_of_cells (cells := group3_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, none, some w1125, none, some w117, none, none,
  none, some w2, some w136, none, none, some w745, none, none, none, none, none, none,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  none, some w32628, none, none, none, none, none, none, some w5, none, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, none, some w1319, some w11315, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26452, some w8487, none, none, none, some w445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w191, none, none, none, some w8610, none, none, none, none, none, none,
  none, none, none, some w29398, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17224, none,
  some w1106, some w149, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23658, some w23805, none, none,
  none, some w12745, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w7835, none, none,
  none, none, none, none, none, none, none, some w12736
]
private def group3_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 0, 702637220965, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 0, 22657143585, 27181422705, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23154751635, 27181283475,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 0, 0, 0, 43914826309, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43914826310, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 965174305, 0, 1450742561, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411479699,
  1679915155, 0, 0, 0, 2844222499, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844201541, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201542
]⟩

private def group3_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632755735, group3_pathWords59, 2, [0, 2, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group3_pathWords59.checked 17902632755735 = true from checked_of_cells (cells := group3_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w107, none, some w117, none, none,
  some w26, some w2, some w285, some w600, none, some w473, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w3888, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, some w13497,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, some w15743, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1572, some w1324,
  some w418, some w1469, none, none, some w613, some w121, some w15, some w1035, some w1270, some w3991, some w1091, some w3859,
  none, none, none, some w4984, none, none, none, none, some w16, some w176, none, none,
  none, none, some w656, some w82, some w352, some w18672, some w5035, some w19229, none, none, none, none,
  none, some w146, some w5261, none, none, some w15495, none, none, none, none, none, none,
  some w159, some w5836, some w13101, some w1003, none, none, none, none, none, none, none, some w200,
  some w6499, some w19218, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, none,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, some w1418
]
private def group3_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 702637560340, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 728117625430, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 726675904120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32373941569, 36833743905,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32373937234,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 36833743380, 41397146132, 45423677972, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 0, 45507351589, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 40922858070, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 45417244007, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 0, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2742440978
]⟩

private def group3_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632845983, group3_pathWords60, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords60.checked 17902632845983 = true from checked_of_cells (cells := group3_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1644, some w1324,
  some w80, some w1469, none, none, some w17, some w121, some w15, some w1763, none, some w246, some w85, some w204,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group3_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373949729, 36833743905,
  40926266145, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group3_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632846007, group3_pathWords61, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords61.checked 17902632846007 = true from checked_of_cells (cells := group3_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w107, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3717, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w8496, some w1690, some w1324,
  some w418, some w1469, none, none, some w436, some w121, some w15, some w6907, some w1413, some w3670, none, some w6523,
  none, none, none, some w9203, none, none, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w895, some w27938, some w6949, some w29779, none, none, none, none,
  none, some w400, some w21, none, none, some w189, none, none, none, none, none, none,
  some w479, some w23, some w181, some w3416, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11237
]
private def group3_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 591152959780, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792712785, 32373941329, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  36947059986, 0, 43914847506, 0, 0, 0, 17739184275, 0, 0,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 32373940564, 36833743140, 41397145892, 45423677732, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209494
]⟩

private def group3_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632845911, group3_pathWords62, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords62.checked 17902632845911 = true from checked_of_cells (cells := group3_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w107, none, some w117, none, none,
  some w26, some w2, some w285, some w477, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w3991, some w1091, some w142,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, none, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group3_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36833743890, 41397146642, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group3_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632846111, group3_pathWords63, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords63.checked 17902632846111 = true from checked_of_cells (cells := group3_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch51 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group4_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group4_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632846231, group4_pathWords0, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords0.checked 17902632846231 = true from checked_of_cells (cells := group4_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5819, some w1324,
  some w80, some w1469, none, none, some w17, some w121, some w15, none, some w1387, some w246, some w85, some w204,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w1196, none, none, none, none,
  none, some w191, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  some w1106, none, none, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366679585, 36833743905,
  40926266145, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 1450742561, 0, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632847927, group4_pathWords1, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group4_pathWords1.checked 17902632847927 = true from checked_of_cells (cells := group4_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w107, none, some w1046, none, none,
  some w26, some w2, some w285, none, some w422, some w473, none, some w3452, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1313, some w188,
  some w1483, some w1469, none, none, some w613, some w121, some w15, some w1035, some w3159, some w607, some w4804, some w3859,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11119, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32366810130,
  36946990098, 40923190290, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2268484626, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632849951, group4_pathWords2, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group4_pathWords2.checked 17902632849951 = true from checked_of_cells (cells := group4_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w473, none, some w3452, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w2459, none, some w10480, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1673, some w1586,
  some w6150, some w15498, none, none, some w613, some w121, some w15, some w5811, some w3159, some w607, some w4804, some w3859,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w12939, some w3996, some w11481, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, some w312,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group4_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 591152960020, 0, 728117957140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373957921, 36947060001,
  40926127425, 45507372321, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32366810130,
  36946990098, 40923190290, 45423678482, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32366809620, 36946989588, 40923189780, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group4_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632850063, group4_pathWords3, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group4_pathWords3.checked 17902632850063 = true from checked_of_cells (cells := group4_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w522, none, none, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, some w2426, none, none, none, some w642,
  none, none, none, none, none, some w9114, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group4_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 1737044260, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737044261, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group4_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632850071, group4_pathWords4, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords4.checked 17902632850071 = true from checked_of_cells (cells := group4_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w165, none, none, none, none,
  none, some w191, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632851991, group4_pathWords5, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords5.checked 17902632851991 = true from checked_of_cells (cells := group4_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w117, none, none,
  some w26, some w2, some w136, none, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, none,
  none, some w5634, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1249, none, some w1324,
  some w418, some w1469, none, none, some w613, some w121, some w1412, some w1035, none, some w3991, some w1091, some w3859,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w2339, some w18880, some w739, none, none, none, none, none, none,
  some w1420, some w90, some w761, some w8639, none, none, none, none, none, none, none, some w1645,
  some w113, some w795, none, none, none, none, none, none, none, none, some w1768, some w10345,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w545, none, none, none, none, some w1840, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4761
]
private def group4_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175105, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 22657143570, 27793174850, 0,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946711653, 40922911845, 45507354949, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40922911830, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 45418104440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209477
]⟩

private def group4_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632854047, group4_pathWords6, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords6.checked 17902632854047 = true from checked_of_cells (cells := group4_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w448, none, some w1324,
  some w80, some w1275, none, none, some w17, some w121, some w1412, none, none, some w246, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w1106, none, none, none, none, some w2532, none, none, none, none, some w1840, none,
  none, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27793175585, 0, 36833743905,
  40926266145, 45507560225, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1450742561, 0, 0,
  0, 0, 2844210209, 0, 0, 0, 0, 1450742546, 0,
  0, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632854071, group4_pathWords7, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords7.checked 17902632854071 = true from checked_of_cells (cells := group4_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w10479, none, none, none, none, none, some w4, some w211, none,
  none, some w1913, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, none, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w18878, some w2218, none, none, none, none,
  none, some w146, some w21, some w10245, some w4803, some w10336, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, some w10343, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group4_pathWords8 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 728117618020, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 0, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40922850660, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059749, 40922850405, 43914847269, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group4_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632854167, group4_pathWords8, 3, [3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords8.checked 17902632854167 = true from checked_of_cells (cells := group4_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, some w1244, none,
  none, some w7514, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w4184, none, none, none, none,
  none, some w191, some w21, some w1447, some w11480, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40922850885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632856087, group4_pathWords9, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group4_pathWords9.checked 17902632856087 = true from checked_of_cells (cells := group4_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, none, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w1412, none, some w254, some w246, none, some w1695,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 0, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632858135, group4_pathWords10, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group4_pathWords10.checked 17902632858135 = true from checked_of_cells (cells := group4_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w246, none, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w2067, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group4_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 0, 0,
  2309182497, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839928
]⟩

private def group4_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632911639, group4_pathWords11, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords11.checked 17902632911639 = true from checked_of_cells (cells := group4_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w4184, none, none, none, none,
  none, some w191, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  none, none, none, some w7272, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12589, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group4_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 0, 0, 0,
  2309191201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309191204, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group4_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632913431, group4_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group4_pathWords12.checked 17902632913431 = true from checked_of_cells (cells := group4_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w473, none, some w3452, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w10475, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w10104, some w130, some w116, some w14, none, some w1503, some w4160,
  some w5028, some w11625, none, none, some w613, some w121, some w15, some w4993, some w3159, some w607, some w4804, some w3859,
  none, none, none, none, some w767, some w3654, none, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w773, some w86, some w4166, some w564, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w19228, none, none, none, none, none, none, none, some w11433,
  some w4373, some w10349, none, none, none, none, none, none, none, none, some w11467, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w11119, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, none, some w2329, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords13 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591152960530,
  0, 728117957650, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 726760952440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612860225, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36828570945,
  40921949505, 45507372353, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 32366810130,
  36946990098, 40923190290, 45423678482, 0, 0, 0, 0, 22567946659, 27180300435,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36947042629, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45423400022, 0, 0,
  0, 0, 0, 0, 0, 36832624935, 41396027687, 45422559527, 0,
  0, 0, 0, 0, 0, 0, 0, 39566185080, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2268484626, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632915471, group4_pathWords13, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group4_pathWords13.checked 17902632915471 = true from checked_of_cells (cells := group4_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w6059, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9138, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group4_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2268484641, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309187364, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group4_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632915479, group4_pathWords14, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords14.checked 17902632915479 = true from checked_of_cells (cells := group4_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w1969, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w7370, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w17547, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group4_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181680945, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827199045, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2302108705, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group4_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632919575, group4_pathWords15, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group4_pathWords15.checked 17902632919575 = true from checked_of_cells (cells := group4_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w1189, none, some w117, none, none,
  some w26, some w2, some w285, some w83, none, some w6564, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, some w700,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w13013,
  some w4372, some w1335, none, none, some w613, some w121, some w203, some w1232, some w851, some w27932, some w11525, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w1675, none, none, none, none, none, none,
  some w832, some w90, some w1708, some w7997, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, none, none, none, none, some w6869, none, none, none, none, none, none,
  none, none, none, some w10069
]
private def group4_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591150871585, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591150871570,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36831654945,
  41395057697, 45507433249, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 32373953554,
  36831654930, 41395057682, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 45507420469, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40923960150, 45507416918, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 0, 0,
  0, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2740352018
]⟩

private def group4_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632977183, group4_pathWords16, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords16.checked 17902632977183 = true from checked_of_cells (cells := group4_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1189, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w13013,
  some w80, some w1335, none, none, some w17, some w121, some w203, some w1232, none, some w2340, some w85, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w1675, none, none, none, none, none, none,
  some w222, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, none, some w1944, none, none, none, none, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12742
]
private def group4_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591150871585, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36831654945,
  40926266145, 45507433249, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36946929474, 40926266130, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844214102
]⟩

private def group4_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632977207, group4_pathWords17, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group4_pathWords17.checked 17902632977207 = true from checked_of_cells (cells := group4_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w823, some w84, some w431, none, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, none, none, none, none, none, none, some w3705, none, some w252,
  none, some w154, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w9202, some w116, some w202, some w1216, some w5819, some w1286,
  some w80, some w4831, none, none, some w3142, some w121, some w203, some w1232, some w1387, none, some w85, some w204,
  none, none, none, none, none, none, none, none, some w2895, some w5300, none, none,
  none, none, some w12816, some w5247, some w1481, some w266, none, some w1196, none, none, none, none,
  none, some w11309, some w3984, some w9303, some w1182, some w2128, none, none, none, none, none, none,
  none, none, none, some w8640, none, none, none, none, none, none, none, some w6480,
  some w2024, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10060
]
private def group4_pathWords18 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442662945, 18630611745, 22675039009, 27186991905, 32366679585, 36946859553,
  40926266145, 45507434017, 0, 0, 15729116514, 18630611730, 22675038994, 27186991890, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23120287860,
  26327292020, 32366470740, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 26327222085, 32373936741, 36827195205, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41390597447, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735892293
]⟩

private def group4_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632978983, group4_pathWords18, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group4_pathWords18.checked 17902632978983 = true from checked_of_cells (cells := group4_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, none, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1313, some w188,
  some w1646, some w41, none, none, some w613, some w121, some w203, some w1232, some w3159, some w607, some w1621, some w88,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, some w546, none, none, none, none,
  none, some w773, some w86, some w7916, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w1923, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, some w806
]
private def group4_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 0, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32366810145, 36946990113,
  40924177185, 45507564577, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 32366810130,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222226
]⟩

private def group4_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632981023, group4_pathWords19, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group4_pathWords19.checked 17902632981023 = true from checked_of_cells (cells := group4_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1189, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w188,
  some w1646, some w1335, none, none, some w17, some w121, some w203, some w1232, some w254, some w2340, some w1621, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w1675, none, none, none, none, none, none,
  some w222, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w8464, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591150871585, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36946990113,
  40924177185, 45507433249, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 32373957954,
  36946929474, 40924177170, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2844213813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632981271, group4_pathWords20, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords20.checked 17902632981271 = true from checked_of_cells (cells := group4_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1362, some w84, none, none, none, some w117, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, some w252,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w2621, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w6882, some w150, some w116, some w7856, some w1216, none, none,
  some w79, some w41, none, none, some w17, some w121, some w7855, some w1232, none, none, none, some w456,
  none, none, none, none, some w3056, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, none, none, none, none, none,
  none, some w191, some w21, some w2813, some w3679, some w2989, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w6480,
  some w2024, some w7426, none, none, none, none, none, none, none, none, some w7386, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, some w23351, none, none,
  some w3951, some w12511, none, none, none, none, none, none, none, none, some w6840, some w14538,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group4_pathWords21 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726674068600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289121585, 15442793505, 18630611745, 23160460065, 27186991905, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 23123691939, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 41390597957, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827194695, 41390597447, 45417129287, 0,
  0, 0, 0, 0, 0, 0, 0, 39479301240, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 642222385, 0, 0, 1417188129, 1685623585, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 1685623570,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group4_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632987159, group4_pathWords21, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords21.checked 17902632987159 = true from checked_of_cells (cells := group4_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w721, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w6136,
  some w80, some w41, none, none, some w17, some w121, some w203, some w1232, none, some w1199, some w85, some w204,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36830537505,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633042487, group4_pathWords22, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords22.checked 17902633042487 = true from checked_of_cells (cells := group4_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w13013,
  some w4372, some w1335, none, none, some w17, some w121, some w203, some w1232, none, some w2340, none, some w1348,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w1675, none, none, none, none, none, none,
  some w222, some w23, some w1708, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2067, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8450
]
private def group4_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36831654945,
  41395057697, 45507433249, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40923960150, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309182497, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838839928
]⟩

private def group4_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633042711, group4_pathWords23, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords23.checked 17902633042711 = true from checked_of_cells (cells := group4_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w6565, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w202, none, none, some w188,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, some w1285, none, some w165, none, none, none, none,
  none, none, none, some w1553, none, some w475, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5870,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w3951, none, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, some w9138, none, some w1051,
  none, none, none, none, none, none, none, some w2429, none, some w17891, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group4_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591151843105, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22675039009, 0, 0, 36946990113,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 36827199060, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 36946997829, 0, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1417188129, 0, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 2309187364, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2838917701, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group4_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633046551, group4_pathWords24, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group4_pathWords24.checked 17902633046551 = true from checked_of_cells (cells := group4_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, none, none, some w117, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, some w211, some w1176,
  none, none, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7856, some w1216, none, none,
  some w79, some w41, none, none, some w17, some w121, some w7855, some w1232, none, none, none, some w456,
  none, none, none, none, some w3388, some w277, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w7370, some w2545, some w10344, none, none, none, none, none, none,
  some w321, some w10234, some w4611, some w1949, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, none,
  some w3951, some w12511, none, none, none, none, none, none, none, none, some w6840, some w14538,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511
]
private def group4_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23160460065, 27186991905, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 23155149219, 27181681059,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827199045, 41390601797, 45417133637, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650950, 41390601302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 0, 1417188129, 1685623585, 0,
  0, 0, 0, 0, 0, 0, 0, 1417188114, 1685623570,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549
]⟩

private def group4_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633050647, group4_pathWords25, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group4_pathWords25.checked 17902633050647 = true from checked_of_cells (cells := group4_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1125, none, some w117, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3001, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w9305,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, some w8543, some w1694, some w8619,
  none, none, none, none, some w1741, some w8487, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w4164, some w896, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36828370545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 0, 22583675299, 27181283475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946712389, 41390589797, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633009687, group4_pathWords26, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords26.checked 17902633009687 = true from checked_of_cells (cells := group4_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w107, none, some w117, none, none,
  some w26, some w2, some w285, some w83, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w613, some w121, some w203, some w1232, none, some w3991, some w1091, some w3859,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, none, none, none, none, none, none,
  none, some w773, some w86, some w7916, some w1948, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, none, some w545, none, none, none, none, none, some w312,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group4_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 22675038994, 27186991890, 0,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36828170085, 41391572837, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group4_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633107999, group4_pathWords27, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords27.checked 17902633107999 = true from checked_of_cells (cells := group4_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w107, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w80, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, some w85, some w204,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, none, some w1944, none, none, none, none, none, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group4_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  40926266145, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group4_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633108023, group4_pathWords28, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group4_pathWords28.checked 17902633108023 = true from checked_of_cells (cells := group4_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w107, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w1313, some w188,
  some w1646, some w1469, none, none, some w17, some w121, some w203, some w1232, some w254, some w246, some w1621, some w3692,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, some w165, none, none, none, none,
  none, some w191, some w21, some w2338, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, none, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w1539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32366810145, 36946990113,
  40924177185, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 32373957954,
  36947060034, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 0, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633112087, group4_pathWords29, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords29.checked 17902633112087 = true from checked_of_cells (cells := group4_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, none, some w117, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7856, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w7855, some w1232, none, some w246, none, some w456,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w871, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3951, some w12511, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group4_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23160460065, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23160460050, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417188129, 1685623585, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group4_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633116183, group4_pathWords30, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords30.checked 17902633116183 = true from checked_of_cells (cells := group4_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w203, some w1232, none, some w246, none, some w456,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w5778, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309190689, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633173527, group4_pathWords31, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group4_pathWords31.checked 17902633173527 = true from checked_of_cells (cells := group4_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, some w5559,
  some w80, some w973, none, none, some w17, some w121, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w250, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group4_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 36946859809,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2271560481, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group4_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633304631, group4_pathWords32, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords32.checked 17902633304631 = true from checked_of_cells (cells := group4_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w117, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w7019,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, some w8551,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, some w8543, some w1694, some w8619,
  none, none, none, none, some w1741, some w8487, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w191, some w21, some w958, none, some w8610, none, none, none, none, none, none,
  some w222, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group4_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 702637220950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 36946724209,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36827522370, 41390925122, 45417456962, 0, 0, 0, 0, 22583675299, 27181283475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946712421, 0, 43914826309, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group4_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633271831, group4_pathWords33, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords33.checked 17902633271831 = true from checked_of_cells (cells := group4_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w281, some w1324,
  some w418, some w141, none, none, some w17, some w121, some w15, some w303, none, some w246, none, some w142,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group4_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32373953569, 36833743905,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2309182497, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group4_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633370391, group4_pathWords34, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords34.checked 17902633370391 = true from checked_of_cells (cells := group4_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, some w303, none, some w246, none, some w456,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w11127, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group4_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2302104609, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group4_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633435671, group4_pathWords35, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group4_pathWords35.checked 17902633435671 = true from checked_of_cells (cells := group4_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w281, some w9321,
  some w4372, some w1335, none, none, some w17, some w121, some w203, some w1232, none, some w2340, none, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, some w162, some w1626, none, none, none, none,
  none, some w191, some w21, some w2338, some w896, some w1675, none, none, none, none, none, none,
  some w222, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group4_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 32373953569, 36946932769,
  41395057697, 45507433249, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2309182497, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group4_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633501463, group4_pathWords36, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords36.checked 17902633501463 = true from checked_of_cells (cells := group4_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, none, none,
  some w79, some w41, none, none, some w17, some w121, some w203, some w1232, none, none, none, some w456,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w1692, some w896, some w5869, none, none, none, none, none, none,
  some w222, some w23, some w4611, some w1949, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, some w4116,
  none, some w2425, none, none, none, none, none, none, none, some w7768, none, some w8392,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426
]
private def group4_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650949, 41390589797, 45417121637, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390601302, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 1165529889, 0, 1702400801, 0,
  0, 0, 0, 0, 0, 0, 1165529874, 0, 1702400786,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260
]⟩

private def group4_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902633566743, group4_pathWords37, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords37.checked 17902633566743 = true from checked_of_cells (cells := group4_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, some w627, none, some w485, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, none, some w2920, some w5917, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, none, some w11749, some w32824,
  none, none, none, none, none, none, none, some w2914, none, some w13487, none, none,
  none, none, none, none, none, none, some w2921, some w19936, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w448, none, none,
  some w80, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, some w1225, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w28322, some w15479, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, some w193, some w17817, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, some w2431, some w17815,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24828, some w17888, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12666
]
private def group4_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 0, 662252714020, 702637560100, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 662302697590, 726727207030, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 728034907495, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 726724073080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27793175585, 0, 0,
  40926266145, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39532439670, 45502181718, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 2557891617, 2744656977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 2557890852, 2744656212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2587107670, 2838765910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739212937
]⟩

private def group4_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909175, group4_pathWords38, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group4_pathWords38.checked 17902636909175 = true from checked_of_cells (cells := group4_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1644, none,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1763, some w1619, none, some w85, some w204,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w8507, none, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, some w11523, some w1356, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w193, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group4_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373949729, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27793175634, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31761930804, 0, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41393924214, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2557891617, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group4_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909239, group4_pathWords39, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords39.checked 17902636909239 = true from checked_of_cells (cells := group4_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w281, none,
  some w80, some w141, none, none, some w17, some w121, some w15, some w373, some w1619, none, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group4_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32373953569, 0,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31763704194,
  0, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group4_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636909367, group4_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords40.checked 17902636909367 = true from checked_of_cells (cells := group4_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5819, some w1286,
  some w80, some w41, none, none, some w17, some w121, some w15, none, some w1387, none, some w85, some w204,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w1196, none, none, none, none,
  none, some w191, some w21, none, some w1182, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7764,
  none, none, none, none, some w193, some w6877, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group4_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366679585, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 45507551540, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926057285, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1134065185, 0, 0, 0,
  0, 2557891617, 2838779425, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group4_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636911159, group4_pathWords41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group4_pathWords41.checked 17902636911159 = true from checked_of_cells (cells := group4_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w1313, some w188,
  some w80, some w3073, none, none, some w17, some w121, some w15, none, some w254, none, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group4_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 32366810145, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164154913, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group4_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636913207, group4_pathWords42, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords42.checked 17902636913207 = true from checked_of_cells (cells := group4_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, none, some w422, none, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  some w15572, none, some w3006, some w13481, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w116, some w14, none, some w1503, none,
  some w3672, some w5594, none, none, some w613, some w121, some w15, some w1224, some w3159, some w607, some w124, some w88,
  none, none, none, some w4985, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w400, some w12900, none, some w13137, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, some w5043, none, none, none, none, none, none, none, some w662,
  some w113, some w15406, none, none, none, none, none, none, none, none, some w4374, some w13221,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24126, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group4_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 0,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  507789189460, 0, 662272697620, 726697207060, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18630611745, 23211909921, 0, 32373957953, 0,
  39502439745, 45502129473, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32366810130,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17538976163, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 31736824341, 0, 41396175381, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43914499431, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 45422559528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2022925586, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group4_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636913231, group4_pathWords43, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group4_pathWords43.checked 17902636913231 = true from checked_of_cells (cells := group4_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group4_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164154913, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group4_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636915223, group4_pathWords44, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords44.checked 17902636915223 = true from checked_of_cells (cells := group4_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w627, none, some w485, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1319, none, none, none,
  some w80, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, none, some w1345, some w326, none, none, none, none,
  none, none, none, none, some w7389, some w2126, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, some w4122, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, some w4120, some w2802,
  none, none, none, none, none, none, none, none, some w10025, some w11224, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group4_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22657143585, 0, 0, 0,
  40926266145, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 39479440965, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 2557887265, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 2468902484, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 2468902469, 2843874117, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group4_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636917303, group4_pathWords45, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords45.checked 17902636917303 = true from checked_of_cells (cells := group4_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w143, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6592, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w9196, some w150, some w116, some w1319, some w483, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, some w522, some w5241, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w352, some w4599, some w1345, some w2218, none, none, none, none,
  none, some w146, some w21, some w871, some w7389, some w10336, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w10343, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, some w4120, some w1198,
  none, none, none, none, none, none, none, none, some w10025, some w11240, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group4_pathWords46 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006006065, 15442793505, 18630611745, 22657143585, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 22085601699, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36946650468, 39479440980, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650213, 39479440965, 43914847269, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 2468902484, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 2468902469, 2844222501, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group4_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636917399, group4_pathWords46, 3, [3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords46.checked 17902636917399 = true from checked_of_cells (cells := group4_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, some w1244, none,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, none, none, none, some w456,
  none, none, none, none, some w319, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2813, some w7389, some w2989, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w5226,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group4_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650693, 39479440965, 43914846789, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group4_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636919319, group4_pathWords47, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group4_pathWords47.checked 17902636919319 = true from checked_of_cells (cells := group4_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w12675
]
private def group4_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741469765
]⟩

private def group4_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636921367, group4_pathWords48, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords48.checked 17902636921367 = true from checked_of_cells (cells := group4_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w845, some w624, none, some w527, some w579, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w311, some w3006, some w13481, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w13480,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, none, none,
  some w3672, some w1204, none, none, some w613, some w121, some w15, some w5249, some w5003, none, some w124, some w88,
  none, none, none, some w11267, some w2209, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w895, some w4595, some w15263, some w4822, none, none, none, none,
  none, some w400, some w86, some w958, some w4177, some w13220, none, none, none, none, none, none,
  some w479, some w90, some w11520, some w29766, none, none, none, none, none, none, none, some w662,
  some w113, some w15406, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24558, some w17816, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group4_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 662272697620, 726697207060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 726697186390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 0, 0,
  39502439745, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544450,
  0, 40926265650, 45507564562, 0, 0, 0, 18630125715, 23204104611, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32373940564, 36828182100, 39502439700, 43797406996, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41392042309, 45418574149, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41392042326, 45418574166, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43914499431, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2468901206, 2744656214, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group4_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636941903, group4_pathWords49, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group4_pathWords49.checked 17902636941903 = true from checked_of_cells (cells := group4_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, none, some w6136,
  some w80, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1285, some w343, some w1526, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6157, some w15451,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, some w6859, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24561, some w17795, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group4_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 0, 36830537505,
  40926266145, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 45420472104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 2467460692, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2470799144,
  2739234600, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group4_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636974647, group4_pathWords50, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group4_pathWords50.checked 17902636974647 = true from checked_of_cells (cells := group4_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, some w6859, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group4_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 2467460692, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group4_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636974743, group4_pathWords51, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords51.checked 17902636974743 = true from checked_of_cells (cells := group4_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, some w2432, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24835, some w17889, none, none, none, none, none, none, none, none,
  none, some w11192
]
private def group4_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  41395058721, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 2557891364, 2838849316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587191080,
  2838849320, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740351625
]⟩

private def group4_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636974871, group4_pathWords52, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords52.checked 17902636974871 = true from checked_of_cells (cells := group4_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, none,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w343, some w13195, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12577, some w3381, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group4_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 41390601812, 43914831444, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301699668, 2586912340, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group4_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636976663, group4_pathWords53, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords53.checked 17902636976663 = true from checked_of_cells (cells := group4_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w7334, some w1285, some w1403, some w165, none, none, none, none,
  none, some w191, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w1355,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1449, some w5870,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9138, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11166, some w14809, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group4_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 30745966164, 36827199060, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45422559864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309187364, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251752,
  2838909992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group4_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636978711, group4_pathWords54, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords54.checked 17902636978711 = true from checked_of_cells (cells := group4_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w143, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w6592, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, some w1285, some w343, some w1526, none, none, none, none,
  none, none, none, some w7370, some w2545, some w10344, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w509, some w1795,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, some w6062, some w6859, some w3813,
  none, none, none, none, none, none, none, some w631, some w17605, some w8444, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11142, some w2589, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group4_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 726674208325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 36827199045, 41390601797, 45417133637, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45417121400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 2301785684, 2467460692, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2467460677, 2744676933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448440,
  2735883896, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group4_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902636982807, group4_pathWords55, 2, [3, 4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords55.checked 17902636982807 = true from checked_of_cells (cells := group4_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w143, some w107, some w443, some w117, none, none,
  some w26, some w2, some w285, none, some w624, some w473, some w527, some w579, none, none, none, none,
  none, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  some w4205, some w19958, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w3440, some w11772, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w1324,
  some w418, some w1469, none, none, some w613, some w121, some w15, some w1035, some w5003, some w3991, some w1091, some w3859,
  none, none, none, none, none, some w755, some w3530, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w773, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w13073, some w4825,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5490, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17492, none, some w25679, none, none, none, none, none, none,
  none, none, none, some w7286
]
private def group4_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508218087985, 591152960545, 662272697665,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 591152960530,
  662251595650, 702637560850, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 728034785125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726778855720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 31763544450,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39584088360, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023371074, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184267111, 0, 2843885879,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742441000
]⟩

private def group4_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637040159, group4_pathWords56, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords56.checked 17902637040159 = true from checked_of_cells (cells := group4_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5816, some w1324,
  some w80, some w1469, none, none, some w17, some w121, some w15, none, some w1619, some w246, some w85, some w204,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w191, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w6408, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17612, some w7286, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group4_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 31763699745, 36833743905,
  40926266145, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2474005537, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2474005544,
  2742441000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group4_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637040183, group4_pathWords57, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords57.checked 17902637040183 = true from checked_of_cells (cells := group4_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1973, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1921, some w2218, none, none, none, none,
  none, some w146, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w642
]
private def group4_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40837019220, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group4_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637040279, group4_pathWords58, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords58.checked 17902637040279 = true from checked_of_cells (cells := group4_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w422, some w473, some w527, some w3452, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, some w4206, some w19953, none, none,
  none, none, none, none, none, none, some w3440, some w11772, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w116, some w14, none, some w1503, some w1902,
  some w6490, some w5594, none, none, some w613, some w121, some w15, some w1224, some w3159, some w607, some w4804, some w3859,
  none, none, none, none, none, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w773, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w870,
  some w18848, some w795, none, none, none, none, none, none, none, none, some w4374, some w13221,
  none, none, none, none, none, none, none, none, none, some w3856, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17344, some w10003, none, none, some w9163, none, none,
  none, none, none, none, some w5489, none, none, some w2383, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group4_pathWords59 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 591152960530,
  662251595650, 728117957650, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728031843895, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726778855720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 18630611745, 23211909921, 0, 32373957953, 36947060033,
  40839374145, 45502129473, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 32366810130,
  36946990098, 40923190290, 45423678482, 0, 0, 0, 0, 0, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40837076535, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 45422559528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861152393, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1668817221, 2022908229, 0, 0, 2742559045, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group4_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637044239, group4_pathWords59, 3, [4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords59.checked 17902637044239 = true from checked_of_cells (cells := group4_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w107, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6595, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1973, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w1412, none, none, some w246, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w445, none, none,
  none, none, some w156, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w191, some w21, some w871, some w9337, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3508,
  some w1106, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group4_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 22657143570, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650213, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182307105, 1450742561, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group4_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637048343, group4_pathWords60, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords60.checked 17902637048343 = true from checked_of_cells (cells := group4_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, some w845, some w624, some w473, some w527, some w579, none, none, none, some w1369,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w62, some w13465, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w3440, some w11772, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, some w14868, some w130, some w116, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, some w613, some w121, some w15, some w5249, some w5003, some w3991, some w1091, some w3859,
  none, none, none, some w11267, some w2209, some w755, some w3530, none, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w928, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w5284, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w13073, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, none,
  none, some w894, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14616, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords61 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 591152960530,
  662251595650, 702637560850, 0, 0, 0, 298082011555, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 702631999060, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 726778855720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892043585, 15729124673, 18630611745, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763544450,
  36833743890, 41397146642, 45423678482, 0, 0, 0, 18630125715, 23204104611, 27180304803,
  31763540115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 41391584852, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39584088360, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 2271559986, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2184279636, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637072911, group4_pathWords61, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group4_pathWords61.checked 17902637072911 = true from checked_of_cells (cells := group4_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6062, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7286
]
private def group4_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2301785684, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742441000
]⟩

private def group4_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637105687, group4_pathWords62, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords62.checked 17902637105687 = true from checked_of_cells (cells := group4_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, some w627, none, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, none, some w127,
  none, some w2314, none, none, none, none, none, none, some w5, none, some w260, some w4438,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w202, some w1216, some w5816, none,
  some w80, some w41, none, none, some w17, some w121, some w203, some w1232, some w1619, none, some w85, some w204,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w21, some w2338, some w1922, some w7985, none, none, none, none, none, none,
  some w222, some w23, some w7388, some w1356, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w193, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group4_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726674207830, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22675039009, 27186991905, 31763699745, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 22675038994, 27186991890, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36827187045, 41390606149, 45417137989, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479440470, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2557891617, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group4_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902637171255, group4_pathWords63, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group4_pathWords63.checked 17902637171255 = true from checked_of_cells (cells := group4_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch52 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group4_seed0, group4_seed1, group4_seed2, group4_seed3, group4_seed4, group4_seed5, group4_seed6, group4_seed7, group4_seed8, group4_seed9, group4_seed10, group4_seed11, group4_seed12, group4_seed13, group4_seed14, group4_seed15, group4_seed16, group4_seed17, group4_seed18, group4_seed19, group4_seed20, group4_seed21, group4_seed22, group4_seed23, group4_seed24, group4_seed25, group4_seed26, group4_seed27, group4_seed28, group4_seed29, group4_seed30, group4_seed31, group4_seed32, group4_seed33, group4_seed34, group4_seed35, group4_seed36, group4_seed37, group4_seed38, group4_seed39, group4_seed40, group4_seed41, group4_seed42, group4_seed43, group4_seed44, group4_seed45, group4_seed46, group4_seed47, group4_seed48, group4_seed49, group4_seed50, group4_seed51, group4_seed52, group4_seed53, group4_seed54, group4_seed55, group4_seed56, group4_seed57, group4_seed58, group4_seed59, group4_seed60, group4_seed61, group4_seed62, group4_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
