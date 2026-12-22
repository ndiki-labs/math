module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group1_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w906, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w1477, some w273, some w15, some w2971, some w328, some w2752, some w124, some w88,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w11567, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group1_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729120274, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43776575318, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group1_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706980895, group1_pathWords0, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords0.checked 17903706980895 = true from checked_of_cells (cells := group1_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w1156, some w7867, some w320, some w2810,
  some w80, some w973, none, none, some w17, some w273, some w1174, some w7866, some w328, some w2752, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12505, some w5210, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w5504, none, none,
  none, none, none, none, none, none, none, some w12670
]
private def group1_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211885345, 27238417185, 31764095777, 36327498529,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211885330, 27238417170, 31764095762,
  36327498514, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468613409, 1737048865, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2739504982
]⟩

private def group1_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706980919, group1_pathWords1, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords1.checked 17903706980919 = true from checked_of_cells (cells := group1_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w782,
  none, some w2558, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w906, none, some w10463,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w273, none, some w2971, none, some w2752, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w18596, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w11567, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29788,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w3376,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w3379, none, some w10100,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w12709, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25540
]
private def group1_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581517261460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700638136150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18648507154, 0, 27737563922, 0,
  36327498514, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36324850324, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43776575318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433955704,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1699324690,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2271552276, 0, 2844217876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2839622230, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839618936
]⟩

private def group1_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706981007, group1_pathWords2, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords2.checked 17903706981007 = true from checked_of_cells (cells := group1_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, some w3651, some w280, some w2595, none, some w6477, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w18596, none, some w29116, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w1198,
  none, none, none, none, none, some w1787, none, none, none, some w25116, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group1_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27238416915,
  0, 36344842659, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36324850324, 0, 43774212244, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2737084533, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group1_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706981015, group1_pathWords3, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords3.checked 17903706981015 = true from checked_of_cells (cells := group1_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w414, some w2804, some w14, some w3154, some w320, some w2810,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w2752, none, some w142,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w3394, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w355, some w29791,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14648, none, some w8451, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25548
]
private def group1_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 15729120289, 19737760545, 23211909921, 27792790305, 31764095777, 36327498529,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36327498514, 0, 45507564306, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45434877304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2309182497, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2302808918, 0, 2839679830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688568
]⟩

private def group1_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706981143, group1_pathWords4, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords4.checked 17903706981143 = true from checked_of_cells (cells := group1_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, some w32449, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, some w31352, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w32452, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w582, some w266, none, some w29237, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27120, some w27704, none, some w4013, none, none, none, none, none, none, none, some w286,
  none, some w10328, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, some w7797, none, some w14856,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, some w1140, none, some w12744, none, none, none, none,
  none, none, none, some w5216, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group1_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 700388309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 581239976230, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700388431000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 32373941844, 36946650708, 0, 43795183764, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 31484162342, 36327498534, 0, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 0, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 2309170772, 0, 2844218916, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 2309170262, 0, 2844218406, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group1_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706982935, group1_pathWords5, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords5.checked 17903706982935 = true from checked_of_cells (cells := group1_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w70, none, some w32588, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32833, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25813, some w414, some w18152, some w1597, some w2972, some w1444, some w27953,
  some w6948, some w4185, none, none, some w17, some w26297, some w1616, some w2971, some w1465, some w27952, none, some w4627,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, some w27944, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, some w29792, none, none, none, none, none, none, none, none, some w355, some w29795,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14632, none, some w3960, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group1_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 581519909665, 0,
  701782070305, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958040440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823540785, 15729120289, 19737699105, 22708445985, 27737563937, 32367797025, 36848493345,
  41396163617, 45507502881, 0, 0, 15729124674, 19737699090, 22708445970, 27737563922, 32367797010,
  36848493330, 0, 45507502866, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844942965, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45434877527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45435020664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2270437686, 0, 2735883638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group1_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706984983, group1_pathWords6, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords6.checked 17903706984983 = true from checked_of_cells (cells := group1_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w70, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w18223, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w18222, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w15321, some w1168, none, none, none, none, none, none,
  some w321, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group1_pathWords7 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23459373857, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23459373842, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41390589557, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group1_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706989079, group1_pathWords7, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords7.checked 17903706989079 = true from checked_of_cells (cells := group1_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w3094, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w274, some w14, some w2972, some w320, some w2810,
  some w1299, some w7988, none, none, some w1477, some w273, some w15, some w2971, some w328, some w2752, some w124, some w88,
  none, none, none, none, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w3987, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3376,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w25541, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group1_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  41391973697, 45438366257, 0, 0, 15729120274, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36273629509, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2839619414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group1_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903707046415, group1_pathWords8, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords8.checked 17903707046415 = true from checked_of_cells (cells := group1_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, some w3538, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w5582, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group1_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 36848431635, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group1_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903707046423, group1_pathWords9, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords9.checked 17903707046423 = true from checked_of_cells (cells := group1_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w1560, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w2745, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w2744, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w1917, none, some w4969, none, none, none, none, none, none, none, some w3376,
  none, some w8411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group1_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23207715617, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23207715602, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1699324705, 0,
  2269750049, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2269750034, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group1_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903707243031, group1_pathWords10, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords10.checked 17903707243031 = true from checked_of_cells (cells := group1_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w143, some w70, some w443, some w11, none, none,
  some w26, some w2, some w285, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w0, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w4205, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w7328, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w328, some w903, some w124, some w88,
  none, none, none, none, some w280, some w7869, some w2289, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w232, some w90, some w7406, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24572
]
private def group1_pathWords11 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 508218087985, 581519909665, 662272697665,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662251407205, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27785468465, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27785251235,
  31764087315, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390712950, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2484242277
]⟩

private def group1_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710650911, group1_pathWords11, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords11.checked 17903710650911 = true from checked_of_cells (cells := group1_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, some w627, some w70, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, some w69, some w527, some w12, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, some w1961, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1156, some w2668, some w320, some w1818,
  some w80, some w2764, none, none, some w4767, some w51, some w1174, some w1845, some w328, some w903, some w85, some w88,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w15270, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w11521, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w10067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group1_pathWords12 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 508219267105, 581519909665, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 581519909650,
  662251595650, 728121033490, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 726974760805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211885345, 27182929953, 31764095777, 36344994353,
  40926266145, 43827755041, 0, 0, 15724799874, 18630613554, 23211885330, 27793175570, 31764095762,
  36344994354, 40926266130, 45507564562, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 39779993445, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41393662070, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2739234690, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group1_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710650927, group1_pathWords12, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group1_pathWords12.checked 17903710650927 = true from checked_of_cells (cells := group1_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w30692, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, some w19489, some w417, none, none, some w1547, none, none, none, none, some w27, some w344,
  none, some w11706, some w3006, some w15716, none, none, none, none, none, some w30691, none, none,
  none, some w6594, none, none, none, none, none, none, some w31013, none, none, some w19939,
  none, none, none, none, none, none, none, some w31237, none, some w32546, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w32545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, some w11332, none, none,
  none, some w5048, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w4822, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w29259, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w1917, none, none, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11225
]
private def group1_pathWords13 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 444566508625, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 444564064675, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581516278420, 662272697620, 700638984340, 0, 0, 0, 0, 0,
  444566508565, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 515994370390, 0, 0, 727008356470, 0, 0, 0,
  0, 0, 0, 0, 559328531815, 0, 700760462695, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700758511945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 27785406785, 0, 0,
  0, 45438367777, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 43797406996, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43797528918, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1699324705, 0,
  0, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843881814
]⟩

private def group1_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710650959, group1_pathWords13, 2, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords13.checked 17903710650959 = true from checked_of_cells (cells := group1_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w884, some w143, some w70, none, some w11, none, none,
  none, some w2, none, some w661, none, some w69, none, some w13447, none, none, none, some w1026,
  none, some w19489, none, some w13369, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w11706, some w2920, some w667, none, none, none, none, none, some w30694, none, none,
  none, some w178, none, none, none, none, none, none, some w31016, none, some w3090, some w19939,
  none, none, none, none, none, none, none, some w31243, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w15754, none, none, none, none,
  none, none, none, none, none, some w32493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, none, none, some w1818,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18618, none, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, some w751, none, some w25131, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w12722,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25559
]
private def group1_pathWords14 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444690801745, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581519909650,
  0, 700438776130, 0, 0, 0, 283826948515, 0, 444564064675, 0,
  581516282275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 581516278420, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444567495445, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 516010160470, 0, 662252562550, 727008356470, 0, 0, 0,
  0, 0, 0, 0, 559581173095, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726960002680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700438774345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 0, 0, 36344994353,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344773268, 0, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45434885752,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  2271560241, 0, 2737345617, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2843881812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839876392
]⟩

private def group1_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710650967, group1_pathWords14, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords14.checked 17903710650967 = true from checked_of_cells (cells := group1_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w19490, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, some w600, some w624, some w69, some w527, some w50, none, none, none, some w476,
  some w4632, none, some w417, some w5076, none, some w1547, none, none, none, none, some w27, some w109,
  some w4846, some w2558, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, some w5353, some w2848,
  none, none, none, none, none, none, none, some w39, none, some w32484, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5825, some w1116, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w234, some w7427,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, some w3132, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17700, some w1581, none, none, none, none, none, none, none, none,
  none, some w5785
]
private def group1_pathWords15 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 444568214065, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 371382634915, 0, 508216641955,
  581517265315, 0, 727013884435, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 581517261460, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700425184615, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344838804, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 2557891092, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586920232,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736018057
]⟩

private def group1_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651023, group1_pathWords15, 2, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords15.checked 17903710651023 = true from checked_of_cells (cells := group1_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w19490, some w143, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, some w62, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, some w2289, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w5825, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w4009, none, none, none, none, none, none, none, some w200,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, some w1917, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17790
]
private def group1_pathWords16 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444568214065, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 662249698900, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  31764087315, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344838804, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 1699324705, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737345622
]⟩

private def group1_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651031, group1_pathWords16, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords16.checked 17903710651031 = true from checked_of_cells (cells := group1_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, some w477, some w624, some w69, some w527, some w7017, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w30688, none, none,
  none, some w6594, none, none, none, none, none, none, some w31011, none, some w4036, some w19942,
  none, none, none, none, none, none, none, some w31235, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w15753, none, none, none, none,
  none, none, none, none, none, some w32583, none, none, none, none, none, none,
  none, none, none, none, none, some w17964, none, none, none, none, none, none,
  some w1905, some w141, none, none, none, none, none, none, none, none, some w124, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, some w23367, none, none,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group1_pathWords17 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 581519909650,
  662251595650, 701530412050, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444564019765, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 515954549590, 0, 662318426230, 727010322550, 0, 0, 0,
  0, 0, 0, 0, 558691399015, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726942307960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701530382665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9485912385, 0, 0, 0, 0, 0, 0,
  41395058721, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 681194817, 0, 0, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group1_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651151, group1_pathWords17, 2, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords17.checked 17903710651151 = true from checked_of_cells (cells := group1_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w100, some w143, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w19942,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1818,
  some w1905, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, none, some w142,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w3835, some w23, some w28339, some w4009, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w29321, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10005, some w2067, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17549, none, some w14815, none, none, none, none, none, none,
  none, none, none, some w25561
]
private def group1_pathWords18 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444690813985, 508218087985, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727010322550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36344994353,
  41395058721, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 39815555190, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845648969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022986529,
  2309182497, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302817639, 0, 2839688551,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839884072
]⟩

private def group1_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651159, group1_pathWords18, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords18.checked 17903710651159 = true from checked_of_cells (cells := group1_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, some w31015, some w70, some w443, some w5099, none, none,
  some w26, some w2, some w730, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w19565, none, none, some w1547, none, none, none, none, some w27, none,
  some w401, none, some w62, none, none, none, none, none, none, some w31, some w31014, some w15631,
  some w3005, some w15717, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w26077, none, some w15, none, some w328, none, none, some w88,
  none, none, none, none, some w3146, none, some w2289, none, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w5290, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w29260, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23454, none, some w4536, none,
  some w17463, none, none, some w12711, none, none, none, none, some w8387, none, some w17464, none,
  none, some w17898, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5229
]
private def group1_pathWords19 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 515994371425, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 515956361635,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 515994370405, 581450312005, 662272696645, 700640102725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15724537730, 0, 23211909906, 0, 31764095762,
  0, 0, 45507564562, 0, 0, 0, 0, 23211884835, 0,
  31764087315, 0, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 43797406021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43797528935, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982799890, 0, 1450742802, 0,
  2022987282, 0, 0, 2839896370, 0, 0, 0, 0, 1450742803,
  0, 2022987283, 0, 0, 2839896355, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843881831
]⟩

private def group1_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651919, group1_pathWords19, 2, [1, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords19.checked 17903710651919 = true from checked_of_cells (cells := group1_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w143, some w70, none, some w11, none, none,
  none, some w2, some w30362, none, some w1117, some w69, none, none, none, none, none, none,
  some w1252, none, some w19565, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, some w15631,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, none, some w14, none, some w320, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w280, none, some w2289, none, none, some w6967, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, none, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8607, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23396, none,
  some w3645, none, some w9996, none, none, some w17933, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12481, none, some w17444, none,
  none, some w17898, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w17767, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14814
]
private def group1_pathWords20 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 363364181890, 0, 517983003970, 581519909650,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 515956361635,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 581450312005, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 0, 23211909921, 0, 31764095777, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 0, 45502191123, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 847856993, 0, 1450742817, 0, 1985255457,
  0, 0, 2843886945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411937811,
  0, 2015647251, 0, 0, 2839896355, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2735900997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839687527
]⟩

private def group1_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710651927, group1_pathWords20, 2, [0, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords20.checked 17903710651927 = true from checked_of_cells (cells := group1_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, some w7459, some w70, some w443, some w5099, none, none,
  some w26, some w2, some w698, none, some w793, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, some w931,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4767, none, some w15, none, some w328, none, none, some w88,
  none, none, none, none, some w6895, none, some w3279, none, none, some w5872, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w29156, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23390, none, some w4536, none,
  some w9118, none, none, some w11214, none, none, none, none, some w23702, none, some w17445, none,
  none, some w14816, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11213
]
private def group1_pathWords21 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 516039154225, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15724799874, 0, 23211909906, 0, 31764095762,
  0, 0, 45507564562, 0, 0, 0, 0, 22708445715, 0,
  32367796755, 0, 0, 45502321683, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43776574055, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826902370, 0, 1450742802, 0,
  1985255986, 0, 0, 2839897986, 0, 0, 0, 0, 1445499923,
  0, 2015777811, 0, 0, 2839896595, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839622247
]⟩

private def group1_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710652943, group1_pathWords21, 2, [1, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords21.checked 17903710652943 = true from checked_of_cells (cells := group1_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w6189, none, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, none, some w422, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w3304, none,
  some w3199, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w4206, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w4134, some w130, some w14946, some w1597, some w11332, some w1444, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w1616, some w1224, some w1465, some w607, some w124, some w88,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w5244, some w82, some w4340, none, some w4375, some w546, none, none, none, none,
  none, some w6107, some w86, some w27527, some w564, some w5584, none, none, none, none, none, none,
  some w27294, some w90, none, some w1055, none, none, none, none, none, none, none, some w27528,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w4374, some w11604,
  none, none, none, none, none, none, none, none, none, some w29335, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group1_pathWords22 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 363364513825, 0, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507789189445, 0, 662338806085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336443015, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899121473, 15729124673, 19767130145, 22708445985, 27785406785, 32367797025, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 22708445970, 27180378498, 32367797010,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23146889748,
  27793175060, 31736824340, 0, 41396175380, 45507555860, 0, 0, 0, 0,
  0, 26752852293, 32373940549, 34918212453, 40926126405, 43863515461, 0, 0, 0,
  0, 0, 0, 32247159350, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 34918212455, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41396027688, 45438349608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863515465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group1_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710654991, group1_pathWords22, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group1_pathWords22.checked 17903710654991 = true from checked_of_cells (cells := group1_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w137, none, some w143, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w25855, some w599, some w340, some w14, some w7328, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w328, some w3535, none, none,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, some w4009, none, none, none, none, none, none, none, some w376,
  some w35, some w29140, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7817
]
private def group1_pathWords23 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 362514326305, 0, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861451825, 15729124385, 18916942625, 23211909921, 27785468465, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774415975, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737337925
]⟩

private def group1_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710659095, group1_pathWords23, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group1_pathWords23.checked 17903710659095 = true from checked_of_cells (cells := group1_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w19471, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, some w845, some w624, some w69, some w527, some w50, none, none, none, some w1369,
  some w4632, none, some w417, some w19617, none, some w1547, none, none, none, none, some w27, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w31, none, some w31238,
  none, some w32547, none, none, none, none, none, none, some w34, some w15619, some w3004, some w19868,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w19946, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1820, some w928, some w3549, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28344, some w19247,
  none, none, none, none, none, none, none, none, none, some w15394, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14616, some w8437, some w10064,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24579, some w1141, none, none, none, none, none, none, none, none,
  none, some w25127
]
private def group1_pathWords24 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 435027126385, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 298082011555, 371382634915, 0, 508216641955,
  558738262435, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 559328532325, 0, 700760463205, 0, 0, 0, 0,
  0, 0, 517983048790, 580126413910, 662272676950, 700641219670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727013856040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39819088680, 45438365992,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790067017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2184279636, 2587002644, 2736879188, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2488693032,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737336649
]⟩

private def group1_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710683663, group1_pathWords24, 2, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords24.checked 17903710683663 = true from checked_of_cells (cells := group1_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w19471, some w143, some w70, none, some w11, none, none,
  none, some w2, none, some w30584, none, some w69, none, some w32502, none, none, none, some w1369,
  none, some w859, none, some w19617, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w31244,
  none, some w178, none, none, none, none, none, none, some w5, some w15619, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w1987, some w19946, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7328, none, some w1818,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19247,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w17790, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12710
]
private def group1_pathWords25 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 435027126385, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435027122050, 0, 581519909650,
  0, 700472183170, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  558738262435, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 559581173605, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580126413910, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 727013856040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27785468465, 0, 36344994353,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438365992,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2737345622, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839687544
]⟩

private def group1_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710683671, group1_pathWords25, 2, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords25.checked 17903710683671 = true from checked_of_cells (cells := group1_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w182, some w143, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w1419, some w280, some w3656, some w2289, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w3987, some w282, some w5580, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25569
]
private def group1_pathWords26 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 434906896945, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630216099, 23211885075, 27189080595,
  31764087315, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 41390606181, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839897896
]⟩

private def group1_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710716439, group1_pathWords26, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords26.checked 17903710716439 = true from checked_of_cells (cells := group1_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w19472, none, some w70, some w443, some w19884, none, none,
  some w26, some w2, none, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, some w31236,
  none, some w6594, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, some w19947, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w18004, none, none, none, none, none, none,
  some w6937, some w1772, none, none, none, none, none, none, none, none, some w1091, some w1748,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, some w23362, none, none,
  none, none, none, none, some w8423, some w17900, none, none, none, none, none, none,
  none, none, some w17617, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25203
]
private def group1_pathWords27 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 435027146785, 0, 581519909665, 662272697665,
  702064924705, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 558691399525, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 727013863720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892961585, 0, 0, 0, 0, 0, 0,
  39819117105, 45438366497, 0, 0, 0, 0, 0, 0, 0,
  0, 41397146642, 45438366482, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678668609, 0, 0, 0, 0, 0,
  0, 2488693537, 2839897905, 0, 0, 0, 0, 0, 0,
  0, 0, 2488693522, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742559049
]⟩

private def group1_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710781967, group1_pathWords27, 2, [0, 1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords27.checked 17903710781967 = true from checked_of_cells (cells := group1_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w19472, some w143, some w70, none, some w19884, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w19947, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w18004, some w25995, some w139, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w2391, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w28346, some w29806,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, some w9996, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23957, none, none, some w9164, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group1_pathWords28 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 435027146785, 508218087985, 581519909665, 0,
  702064924705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727013863720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10892961585, 14870157345, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 39819096360, 45438366504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 1985255457,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1932039254, 0, 0, 2742559830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group1_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710781975, group1_pathWords28, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group1_pathWords28.checked 17903710781975 = true from checked_of_cells (cells := group1_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w84, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, some w5880, some w83, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, some w694,
  none, some w5381, none, none, none, none, none, none, some w34, none, some w260, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w2745, some w2075, some w320, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w2744, some w692, some w328, some w903, some w124, some w88,
  none, none, none, none, some w12821, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2601, some w1922, some w11610, none, none, none, none, none, none,
  some w232, some w90, some w3288, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25043
]
private def group1_pathWords29 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 434991899425, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 371314633090, 434991899410, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728033740645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23207715617, 27186993713, 31764095777, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23207707155, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 41390606149, 45501990757, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41392043094, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735900489
]⟩

private def group1_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710913039, group1_pathWords29, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group1_pathWords29.checked 17903710913039 = true from checked_of_cells (cells := group1_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w30594, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, some w8018, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, some w30593, some w417, none, none, some w1547, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, some w906, none, some w32831,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1477, none, none, some w2971, some w328, none, none, some w88,
  none, none, none, none, none, some w12866, some w2289, none, none, some w13224, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w232, none, none, some w1055, none, none, none, none, none, none, none, none,
  none, some w8630, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23457, none, none, some w3376,
  some w23986, none, none, some w2488, none, none, none, none, none, some w23828, some w23984, none,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w12721
]
private def group1_pathWords30 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 435807299905, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 435807144355, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 726943303510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729120274, 0, 0, 27737563922, 31764095762,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 27737555475,
  31764087315, 0, 0, 45438435859, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 0, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982800258, 0, 0, 1699324690,
  1967760146, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  1699316243, 1967751699, 0, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874391
]⟩

private def group1_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903711175183, group1_pathWords30, 2, [1, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords30.checked 17903711175183 = true from checked_of_cells (cells := group1_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w143, some w70, some w1561, some w11, none, none,
  some w10374, some w2, some w19410, none, some w30924, some w69, some w1396, some w11773, none, none, none, none,
  some w19409, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, some w19937, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w6585, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12775, some w139, some w14, some w7328, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18334, some w328, some w903, some w15271, some w11605,
  none, none, none, none, some w280, some w18332, some w2289, none, some w16, some w10350, none, none,
  none, none, some w73, some w22, none, none, some w2986, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w19235, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w13172, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24034, none, some w24580, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217
]
private def group1_pathWords31 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 508218087985, 581519909665, 662268372865,
  728121033265, 0, 0, 251596797970, 298089816850, 371381741890, 0, 508225532290, 581519909650,
  662255920450, 727013884210, 0, 0, 0, 0, 371381651875, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726960015205, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700642190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15724799873, 18630613553, 23211909921, 27785468465, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27784358210, 31764095762,
  36344994354, 39819116850, 45438367762, 0, 0, 0, 0, 23211885075, 27784268195,
  31764087315, 0, 40926265875, 45438367763, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41390995028, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 45434898277, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985255442, 0, 2488694802, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩

private def group1_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903712748055, group1_pathWords31, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords31.checked 17903712748055 = true from checked_of_cells (cells := group1_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, none, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w1331, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w5534, some w1995, some w1818,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w9232, some w2119, some w903, some w1997, some w771,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, none, some w4170, some w15453, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w6872, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group1_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27786908705, 31764087585, 36344994353,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27786908690, 31764087570,
  36344994354, 39819117330, 43896951826, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 39763281765, 45433980773, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2743559490, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group1_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714845215, group1_pathWords32, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords32.checked 17903714845215 = true from checked_of_cells (cells := group1_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19491, none, some w70, none, some w616, none, none,
  some w26, some w2, some w5057, some w600, none, some w69, some w354, some w615, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2558, some w2842, some w580, none, none, none, none, none, some w30697, none, none,
  none, some w9504, none, none, none, none, none, none, some w31022, none, none, some w19940,
  none, none, none, none, none, none, none, some w31255, none, some w32611, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w32609, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, none, some w903, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5825, none, some w3294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, some w894, none, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25560
]
private def group1_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444590540065, 0, 581519909665, 0,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 444690797650, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517261460, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444590539045, 0, 0, 0, 726942320485, 0, 0, 0, 0,
  0, 0, 516378858070, 0, 0, 727009278070, 0, 0, 0,
  0, 0, 0, 0, 565480334695, 0, 702382417255, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351221065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 0,
  36344994354, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344838804, 0, 43896951316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 2271559986, 0, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839879992
]⟩

private def group1_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714845327, group1_pathWords33, 2, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords33.checked 17903714845327 = true from checked_of_cells (cells := group1_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w19491, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, some w19940,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4988, some w14, some w5534, none, none,
  none, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, none, none, some w7421, none, none, none, none,
  none, some w146, none, none, none, some w7428, none, none, none, none, none, none,
  none, none, none, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w3645, some w9108, none, none, none, some w25217, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w472, none, none, none, some w2662,
  none, none, none, none, none, some w1787, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group1_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444590540065, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727009278070, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19737760305, 23211909921, 27786908705, 0, 0,
  0, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 45435029349, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450742817, 1699316513, 0,
  0, 0, 2743682337, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737073444, 0, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group1_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714845335, group1_pathWords34, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords34.checked 17903714845335 = true from checked_of_cells (cells := group1_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w100, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w1995, some w1818,
  some w1980, some w141, none, none, some w17, some w2879, some w15, some w3271, some w2119, some w903, some w1997, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w3835, some w23, none, some w192, none, none, none, none, none, none, none, some w3667,
  some w170, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17614, some w427, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group1_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444690813985, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764087585, 36344994353,
  39819117345, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764087570,
  36344994354, 39819117330, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 40853718375, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2485343864,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group1_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714845463, group1_pathWords35, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords35.checked 17903714845463 = true from checked_of_cells (cells := group1_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w4018, none, some w8034, some w70, none, some w616, none, none,
  some w26, some w2, some w5057, none, some w793, some w69, some w354, some w615, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w31023, some w931,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25829, none, none, some w14, none, some w1995, none,
  none, some w29369, none, none, none, none, some w15, none, some w2119, none, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w5042, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w29368, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23353, none, none,
  some w23690, none, some w11110, none, none, some w7295, none, none, none, none, some w4536, none,
  some w24091, none, none, some w25218, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, none, none, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group1_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363364644385, 0, 516378875425, 581519909665, 0,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 517982995810, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 516378858085, 581466040645, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326616385, 0, 0, 23211909921, 0, 31764087585, 0,
  0, 43898918433, 0, 0, 0, 0, 23211909906, 0, 31764087570,
  0, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 43896938821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43898901095, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078193, 0, 0, 1419277857, 0, 2022987297,
  0, 0, 2839896625, 0, 0, 0, 0, 1450742802, 0,
  2017104914, 0, 0, 2743682402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 0, 0, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group1_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714847247, group1_pathWords36, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords36.checked 17903714847247 = true from checked_of_cells (cells := group1_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, some w38, some w616, none, none,
  none, some w2, some w136, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w5534, some w1995, some w3536,
  some w1980, some w29816, none, none, some w17, some w359, some w15, none, some w2119, some w3535, some w1997, some w29815,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w4170, some w7430, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, none, none, none, some w4552, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group1_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27786908705, 31764087585, 36344275745,
  39819117345, 45439484705, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31764087570,
  36344275730, 39819117330, 45439484690, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 39763281765, 45503030373, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 0,
  0, 0, 2743559201, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group1_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714853399, group1_pathWords37, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords37.checked 17903714853399 = true from checked_of_cells (cells := group1_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w15552, none, some w70, none, some w616, none, none,
  some w26, some w2, some w5057, some w636, none, some w69, some w354, some w615, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w31256,
  none, some w32612, none, none, none, none, none, none, some w34, some w2309, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w15756, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9232, none, some w903, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w679, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w15456,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23829,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w3966, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group1_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435027150625, 0, 581519909665, 0,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 434886056050, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 565480335205, 0, 702382417765, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727013859640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27786908690, 0,
  36344994354, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438366264,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1699316498,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group1_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714910735, group1_pathWords38, 2, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords38.checked 17903714910735 = true from checked_of_cells (cells := group1_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w15552, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w15756, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25842, some w26019, some w139, some w14, some w5534, some w1995, some w5272,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w26744, some w2119, some w903, some w1997, some w3689,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w3987, some w4170, some w5580, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w28345, some w15456,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group1_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 435027150625, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727013859640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190065, 15187928865, 18630613553, 23211909921, 27786908705, 31764087585, 36848431665,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27189196914, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 39763281765, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 39819092280, 45438366264,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group1_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714910743, group1_pathWords39, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords39.checked 17903714910743 = true from checked_of_cells (cells := group1_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w30596, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, some w185, none, some w32834,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w18327, some w1995, some w2810,
  some w1980, some w19249, none, none, some w17, some w273, some w15, some w26832, some w2119, some w2752, some w1997, some w29811,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w96, some w23, some w28335, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3806, some w9108, none, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group1_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 435808801825, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 726958049110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27737555745, 31764087585, 36327498529,
  39819117345, 45438436129, 0, 0, 15729124674, 18648507154, 23211909906, 27737555730, 31764087570,
  36327498514, 39819117330, 45438436114, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39763281750, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468637985, 1699316513, 0,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group1_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715369495, group1_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords40.checked 17903715369495 = true from checked_of_cells (cells := group1_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, some w1984, some w70, some w443, some w616, none, none,
  some w26, some w2, some w5057, none, some w624, some w69, some w354, some w615, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12854, some w1995, some w1818,
  some w1980, some w5048, none, none, some w4767, some w51, some w15, some w9232, some w2119, some w903, some w1997, some w771,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w11214, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group1_pathWords41 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 508225533985, 581519909665, 662272697665,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 508216715650, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27189196833, 31764087585, 36344994353,
  39819117345, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27786908690, 31764087570,
  36344994354, 39819117330, 43896951826, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2839897986, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group1_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903719039503, group1_pathWords41, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group1_pathWords41.checked 17903719039503 = true from checked_of_cells (cells := group1_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w30088, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, some w2558, some w3439, some w4432, none, none, none, none, none, some w30708, none, none,
  some w196, some w178, none, none, none, none, none, none, some w31031, none, some w3198, some w2848,
  none, none, none, none, none, none, none, some w31276, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w32443, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w2147, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w2146, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, some w7338, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w5825, some w8584, some w7415, none, none, none, none,
  none, some w146, some w27315, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w27577, some w882, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w29234, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group1_pathWords42 : PathTable 10 := ⟨#[
  0, 160650533425, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 581517261460, 662249498500, 700387326100, 0, 0, 0, 0, 0,
  444606329125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 516631499350, 0, 662249490550, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 569522595175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387326025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27787895585, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  31761664419, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344838804, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32289468709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 35595162198, 41390590070, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43794200649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group1_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723233943, group1_pathWords42, 3, [5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords42.checked 17903723233943 = true from checked_of_cells (cells := group1_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w100, some w132, some w70, some w2466, some w32843, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w32842, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w1818,
  some w28365, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w903, some w28364, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w3835, some w23, some w882, some w3297, none, none, none, none, none, none, none, some w3667,
  some w2984, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w772, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25168
]
private def group1_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444690813985, 508224447265, 581519909665, 662320940065,
  727065187105, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 727065187090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36344994353,
  39870419745, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36344994354, 39870419730, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 41390590070, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 40871474535, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891361, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740353097
]⟩

private def group1_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723234071, group1_pathWords43, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group1_pathWords43.checked 17903723234071 = true from checked_of_cells (cells := group1_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1228, none, some w132, some w70, none, none, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2455, some w931,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, some w1278, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17989, none, none, some w14, none, some w320, some w1818,
  none, none, none, none, none, none, some w15, none, some w328, some w903, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w6929, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w18556,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9957, none, none,
  some w1702, none, some w11108, some w17550, none, none, none, none, none, none, some w2065, none,
  some w9999, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2204, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group1_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 581466040645, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326678065, 0, 0, 23211909921, 0, 31764095777, 36344994353,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36341786949, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 35595162215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 643078705, 0, 0, 1418306337, 0, 2018091809,
  2303025713, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  2018091794, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group1_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723235855, group1_pathWords44, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords44.checked 17903723235855 = true from checked_of_cells (cells := group1_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, some w931,
  some w2226, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17989, some w3386, some w1310, some w14, some w2147, some w320, some w10209,
  some w79, some w41, none, none, some w17, some w51, some w15, some w2146, some w328, some w903, none, none,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, some w10315, none, none, none, none,
  none, some w87, some w21, some w6929, some w5850, some w4820, none, none, none, none, none, none,
  some w27316, some w23, some w882, some w918, none, none, none, none, none, none, none, some w18556,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w29122, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group1_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 581466040645, 662249568325, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326678065, 15728924193, 17825307185, 23211909921, 27787895585, 31764095777, 36341848625,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27787895570, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 43774277780, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341786949, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32289468710, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 35595162215, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774277705, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group1_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723235863, group1_pathWords45, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords45.checked 17903723235863 = true from checked_of_cells (cells := group1_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2440, some w2147, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w2536, some w2146, some w328, some w3535, none, none,
  none, none, none, none, some w280, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, some w871, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, some w918, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5206, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6419
]
private def group1_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161578273, 27787895585, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23161578258, 27787895570, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447666465, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737080165
]⟩

private def group1_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723242007, group1_pathWords46, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords46.checked 17903723242007 = true from checked_of_cells (cells := group1_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w1228, none, some w132, some w70, none, some w4440, none, none,
  some w26, some w2, some w1227, some w636, some w131, some w69, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w19623,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w2309, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w3094, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, some w2146, none, some w903, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, some w3987, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, some w3376,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w1686, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group1_pathWords47 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 371385279250, 434886056050, 508224447250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 569522595685, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27787895570, 0,
  36344994354, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36273629509, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 1699324690,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group1_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723299343, group1_pathWords47, 2, [1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords47.checked 17903723299343 = true from checked_of_cells (cells := group1_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w1228, some w182, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w19623,
  some w196, some w178, none, none, none, none, none, none, some w5, some w2309, some w1513, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w3094, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w2147, none, some w5272,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, some w3987, none, some w5580, none, none, none, none, none, none,
  none, some w23, none, some w3547, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1794,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9111, none, some w631, none, some w11179, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7816
]
private def group1_pathWords48 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371385279265, 434906896945, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 569522595685, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 662249636950, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27787895585, 0, 36848431665,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1730390341, 0, 2309165637, 0, 2735896645, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737268040
]⟩

private def group1_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723299351, group1_pathWords48, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords48.checked 17903723299351 = true from checked_of_cells (cells := group1_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w9427, some w132, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w9426, some w131, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, some w185, some w1986, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14983, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w14982, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12660
]
private def group1_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 435809788705, 508224447265, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 435809788690, 508224447250, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23492928289, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23492928274, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737080150
]⟩

private def group1_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723758103, group1_pathWords49, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords49.checked 17903723758103 = true from checked_of_cells (cells := group1_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w1228, none, some w132, some w70, some w443, some w5099, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w650, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1163, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2147, some w320, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w15, some w2146, some w328, some w903, some w124, some w88,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w232, some w90, some w1623, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9999, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group1_pathWords50 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371385279265, 0, 508224447265, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249686375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27787895585, 31764095777, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27787895570, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390605398, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2018091794, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group1_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903727428111, group1_pathWords50, 3, [1, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords50.checked 17903727428111 = true from checked_of_cells (cells := group1_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w299, some w2907, some w70, none, some w11, none, none,
  some w26, some w2, some w285, some w298, some w2834, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12874, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w6112, some w328, some w903, some w124, some w88,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, none, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w11571, none, none, none, none, none, none, none, some w268,
  some w113, some w29157, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17428, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group1_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444617827105, 508292641345, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444617827090, 508292641090, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27788614193, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789883478, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776574823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985516562, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group1_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740011039, group1_pathWords51, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords51.checked 17903740011039 = true from checked_of_cells (cells := group1_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w299, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w298, none, some w69, none, some w50, none, none, none, some w476,
  none, some w30709, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  some w699, some w2558, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, some w32829,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w4988, none, none, none, some w1818,
  none, some w1037, none, none, none, some w51, none, none, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5825, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11034, none, some w1008,
  none, none, none, some w6401, none, some w1119, none, none, none, some w2064, none, none,
  none, some w10013, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w9187,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25542
]
private def group1_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444615182755, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508292641300, 581517261460, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726943291510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 19737760305, 0, 0, 0, 36344994353,
  0, 45507564081, 0, 0, 0, 18630613554, 0, 0, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344838804, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312257, 0, 1166648097, 0, 0, 0,
  2236195617, 0, 2844222753, 0, 0, 0, 1166648082, 0, 0,
  0, 2236195602, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2844074772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622232
]⟩

private def group1_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740011151, group1_pathWords52, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords52.checked 17903740011151 = true from checked_of_cells (cells := group1_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w2848,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w6112, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, some w2599, some w6477, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w5825, none, some w7421, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w5579, none, none, none, none, none, none, none, some w200,
  some w35, some w10327, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w25115, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group1_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  31768265235, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344838804, 0, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43793352039, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2737084502, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group1_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740011159, group1_pathWords53, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords53.checked 17903740011159 = true from checked_of_cells (cells := group1_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w2684, some w5054, some w3, some w30473, some w299, some w634, some w70, some w6573, some w32841, none, none,
  some w26, some w2, some w698, some w298, some w793, some w69, some w7007, some w50, none, none, none, none,
  some w30472, none, some w31038, none, none, some w5100, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, none, some w931,
  none, some w800, none, none, none, none, none, none, some w1005, none, some w813, none,
  none, none, none, none, none, none, none, some w1124, none, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w1881, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12874, some w320, some w1818,
  some w28360, some w29814, none, none, some w26080, some w51, some w15, some w6112, some w328, some w903, some w124, some w88,
  none, none, none, some w8471, some w6895, some w9225, some w3279, some w27591, some w28359, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w266, some w6946, some w11623, none, none, none, none,
  none, some w239, some w86, some w6929, some w1288, some w1359, none, none, none, none, none, none,
  some w18476, some w18559, some w4612, some w9407, none, none, none, none, none, none, none, some w18560,
  some w7394, some w10362, none, none, none, none, none, none, none, none, some w337, some w29789,
  none, none, none, none, none, none, none, none, none, some w19098, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17764
]
private def group1_pathWords54 : PathTable 10 := ⟨#[
  0, 165227567665, 251596928545, 298089816865, 379939170625, 444617827105, 517983069505, 581519909665, 662270608705,
  727015973425, 0, 0, 251665994770, 298089816850, 361107130210, 444617827090, 517982995810, 581519909650,
  662251603810, 728121033010, 0, 0, 0, 0, 379939015075, 0, 516841097635,
  0, 0, 727015973395, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 516815466790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 572466074215, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388443465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27788614193, 31764095777, 36344994353,
  39821206065, 45438498337, 0, 0, 15724808034, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 17488513443, 22708445715, 26328009123,
  32367796755, 35804760483, 39821206035, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946650708, 41391913044, 45505454868, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36341786949, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32300966694, 35779129638, 41390725238, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 35779129959, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45433955928,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795318089, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735891785
]⟩

private def group1_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740013071, group1_pathWords54, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group1_pathWords54.checked 17903740013071 = true from checked_of_cells (cells := group1_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w299, none, some w70, none, some w32540, none, none,
  some w26, some w2, none, some w298, none, some w69, none, some w50, none, none, none, some w4393,
  none, some w30613, none, some w31282, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w32830, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, some w407, none, some w5299, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, some w14619, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w8441, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14750
]
private def group1_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  700740634945, 0, 0, 251665994770, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 436058802595, 0,
  572960885155, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943299160, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 45433910872,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 2238128916, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2735896662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735896152
]⟩

private def group1_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740076559, group1_pathWords55, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords55.checked 17903740076559 = true from checked_of_cells (cells := group1_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2259,
  some w112, some w97, none, some w32457, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, some w129, some w3731,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w956, some w407, none, some w29243, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w27587,
  none, some w10327, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, some w17507, none, some w12732,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23948, some w1140, none, some w2206, none, none, none, none,
  none, none, none, some w24226, none, some w351, none, none, none, none, none, none,
  none, none, none, some w14750
]
private def group1_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 442939119700,
  508292641060, 591146415700, 0, 700389415060, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 662249429110, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31768290084, 36946736724, 0, 43796289684, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 35779129639, 0, 43793352039, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 2267101844, 0, 2844092196, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916441686, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 2236195623, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735896152
]⟩

private def group1_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740076567, group1_pathWords56, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords56.checked 17903740076567 = true from checked_of_cells (cells := group1_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, some w129, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w12867, some w2599, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w19064, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, none,
  none, some w1917, none, some w6401, none, none, none, none, none, none, none, some w3376,
  none, some w10013, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group1_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27741733395,
  31768265235, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 0, 0, 1699324705, 0,
  2236195617, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2236195602, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group1_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740535319, group1_pathWords57, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords57.checked 17903740535319 = true from checked_of_cells (cells := group1_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, some w299, some w30932, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, some w298, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w30931, none, none, some w1547, none, none, none, none, some w27, none,
  some w699, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12874, some w320, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w15, some w6112, some w328, some w903, some w124, some w88,
  none, none, none, none, some w3146, some w26771, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w398, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25042
]
private def group1_pathWords58 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 444617827105, 508284873025, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 444617827090, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508284717475,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27788614193, 31764095777, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27248380323,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891602, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735899977
]⟩

private def group1_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903744205327, group1_pathWords58, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group1_pathWords58.checked 17903744205327 = true from checked_of_cells (cells := group1_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, some w299, some w10411, some w70, none, some w11, none, none,
  none, some w2, some w1227, some w298, some w10410, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w11325, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w11324, some w328, some w903, none, none,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11108, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group1_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 444617827105, 508287361825, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 444617827090, 508287361810, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27251024673, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27251024658, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2018091809,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group1_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903756788247, group1_pathWords59, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group1_pathWords59.checked 17903756788247 = true from checked_of_cells (cells := group1_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w2038, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, some w2037, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w944, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1249, some w320, some w2892,
  some w79, some w41, none, none, some w1570, some w349, some w15, some w1035, some w328, some w2975, some w124, some w88,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1672, none, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4310, none,
  none, none, none, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25060
]
private def group1_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517095400210, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175105, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 31764095762,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1451860754, 0,
  0, 0, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736035941
]⟩

private def group1_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773565471, group1_pathWords60, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords60.checked 17903773565471 = true from checked_of_cells (cells := group1_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w2038, some w70, none, some w13, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w1156, some w448, some w320, some w2892,
  some w80, some w1334, none, none, some w17, some w349, some w1174, none, some w328, some w2975, some w85, some w1358,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17325, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5504
]
private def group1_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517095400225, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211885345, 27793175585, 31764095777, 36059063073,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211885330, 0, 31764095762,
  36059063058, 40926266130, 45506446098, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451836193, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2739504997
]⟩

private def group1_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773565495, group1_pathWords61, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group1_pathWords61.checked 17903773565495 = true from checked_of_cells (cells := group1_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, some w2558, none, some w4432, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, some w247, some w32438, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w510, some w22, some w484, none, none, some w29115, none, none, none, none,
  none, some w146, some w1945, none, none, some w1168, none, none, none, none, none, none,
  some w159, none, none, some w918, none, none, none, none, none, none, none, none,
  none, some w5286, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, some w4967, some w515, none, none, some w1198,
  none, none, none, none, none, some w8397, some w2282, none, none, some w17787, none, none,
  none, none, none, none, some w1865, none, none, some w14763, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group1_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700387203175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43774208148, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 1754935588, 2023371044, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 1754935589, 2023371045, 0, 0, 2737084517, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2737084534, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group1_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773565591, group1_pathWords62, 2, [3, 4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group1_pathWords62.checked 17903773565591 = true from checked_of_cells (cells := group1_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w2038, some w70, none, some w2776, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w32832, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w489, some w2804, some w14, some w3154, some w27242, some w2892,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w27241, some w2975, none, some w142,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w3394, some w27240, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w23, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w348, some w29790,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10005, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14815
]
private def group1_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517095400225, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726958036615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 15729054753, 19737760545, 23211909921, 27792790305, 31819322145, 36059063073,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31819322130,
  36059063058, 0, 45507564306, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792777525, 31819309365, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022986529,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839688551
]⟩

private def group1_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773565719, group1_pathWords63, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group1_pathWords63.checked 17903773565719 = true from checked_of_cells (cells := group1_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch16 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w65, none, some w3, none, none, some w2038, some w70, none, none, none, none,
  some w26, some w2, some w698, none, some w2037, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w944, some w931,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w1278, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, some w320, some w2892,
  none, some w13181, none, none, some w1570, some w349, some w15, none, some w328, some w2975, some w124, some w88,
  none, none, none, some w1173, some w6895, none, some w3279, some w12985, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w266, none, some w1451, none, none, none, none,
  none, some w1816, some w86, some w18570, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10323, none, none, none, none, none, none, none, none, some w1576, some w11602,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14593, none, none, some w14847, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11213
]
private def group2_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517095400210, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 31764095777, 36059063073,
  0, 43795319105, 0, 0, 15729054738, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22708445715, 0,
  32367796755, 36341631395, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36005194053, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789883495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 45433955960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019701061, 0, 0, 2844139845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2839622247
]⟩

private def group2_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773567503, group2_pathWords0, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords0.checked 17903773567503 = true from checked_of_cells (cells := group2_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w198, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1278, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, none, some w10315, none, none, none, none,
  none, some w671, some w21, some w18570, none, some w29126, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group2_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 0, 43774277780, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36005194053, 0, 43774282053, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group2_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773567511, group2_pathWords1, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords1.checked 17903773567511 = true from checked_of_cells (cells := group2_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w30097, some w30169, some w3, none, none, some w2038, some w70, none, some w32838, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w32837, none, none, none, none, some w30440, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w30765, none, some w31291,
  none, some w32458, none, none, none, none, none, none, none, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w31289, none, none, none, none,
  none, none, none, none, none, none, none, some w3094, none, none, none, none,
  none, none, none, none, none, some w32460, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w342, some w14, some w4994, some w320, some w2892,
  some w28352, some w29810, none, none, some w26079, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, none, some w26414, some w3656, none, some w3538, some w28351, some w3688, none, none,
  none, none, some w26461, some w26951, some w27060, some w407, some w343, some w7416, none, none, none, none,
  none, some w26795, some w27055, some w3987, some w7402, some w29244, none, none, none, none, none, none,
  some w27053, some w27653, none, some w5582, none, none, none, none, none, none, none, some w27623,
  none, none, none, none, none, none, none, none, none, none, none, some w29242,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, some w23356, none, some w23594,
  none, none, none, some w5493, none, none, none, none, none, some w6044, none, none,
  none, some w24244, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17507
]
private def group2_pathWords2 : PathTable 10 := ⟨#[
  0, 169757415985, 251596801825, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  727013945905, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013945875, 0, 0, 0, 0, 371634289300, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  448590489925, 0, 577439508805, 0, 700389427525, 0, 0, 0, 0,
  0, 0, 0, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 576945008935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389549385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18631729953, 23211909921, 27189080625, 31764095777, 36059063073,
  39819178545, 45438371617, 0, 0, 15724800114, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 22708384275, 27189080595,
  0, 36848431635, 39819178515, 45438366227, 0, 0, 0, 0, 23205067412,
  28036905620, 30663083604, 36946736724, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 27683694917, 30622259301, 36273629509, 41390602341, 43796302149, 0, 0, 0,
  0, 0, 0, 30622258262, 36276180054, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36059063079, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43796288664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 661166641, 0, 1233547825, 0, 0, 0,
  2303026977, 0, 0, 0, 0, 0, 1164483122, 0, 0,
  0, 2253691442, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267101844
]⟩

private def group2_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773630983, group2_pathWords2, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords2.checked 17903773630983 = true from checked_of_cells (cells := group2_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30441, none, some w2038, some w70, some w4037, some w32840, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w32839, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w26416, some w1790, some w320, some w1765,
  some w28354, some w1772, none, none, some w17, some w349, some w26415, some w1762, some w328, some w1743, some w28353, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w5595, none, none, none, none,
  none, some w671, some w21, some w2391, some w5026, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w29793,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8423, some w6433, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25204
]
private def group2_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371635950625, 0, 517095400225, 581519909665, 662356513825,
  727013946145, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 727013946130, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22708384545, 27189080865, 31764095777, 36848431905,
  39819178785, 45438366497, 0, 0, 15729124674, 18631729938, 22708384530, 27189080850, 31764095762,
  36848431890, 39819178770, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45506572580, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36844943205, 40910393925, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45434877800,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2488693537, 2844160801, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742576457
]⟩

private def group2_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903773696535, group2_pathWords3, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group2_pathWords3.checked 17903773696535 = true from checked_of_cells (cells := group2_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w2508, some w1, some w2131, none, some w30771, some w2038, some w70, none, some w11, none, none,
  none, some w2130, none, some w30770, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2688, some w155,
  some w2770, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, some w3320, some w2230,
  none, none, none, none, none, none, none, some w6, some w247, some w32430, none, none,
  none, none, none, none, none, none, some w2616, none, none, none, none, none,
  none, none, none, none, none, some w2702, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w3973, some w2972, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w4143, some w2971, some w328, some w2975, none, none,
  none, none, none, none, some w26532, some w2595, some w27126, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w29233, none, none, none, none, none, none, none, none, some w348, some w5577,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11098, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group2_pathWords4 : PathTable 10 := ⟨#[
  0, 156085295665, 251665994785, 298341475105, 0, 448644358945, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298341475090, 0, 448644358930, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 375417090340, 435815067940,
  504266109220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249428870, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386477655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386211465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23463568161, 27737563937, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23463568146, 27737563922, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23463543315, 27238416915,
  31516606995, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43793352279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774138216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1967760161,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group2_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903774089751, group2_pathWords4, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group2_pathWords4.checked 17903774089751 = true from checked_of_cells (cells := group2_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, some w2038, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, none, some w2037, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w944, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26078, none, some w14, none, some w320, none,
  none, some w5048, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3146, none, some w2289, none, none, some w29807, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, none, none, some w9396, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1144, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23395, none,
  some w1640, none, some w850, none, none, some w25571, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, some w12547, none,
  none, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14586, none, none, some w4130, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group2_pathWords5 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 517095400225, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 0, 517095400210, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15724800033, 0, 23211909921, 0, 31764095777, 0,
  0, 45438367777, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 23211884835, 0,
  31764087315, 0, 0, 45438370323, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 0, 0, 45433915237, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 847734081, 0, 1451860769, 0, 1988731681,
  0, 0, 2839898145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 2019901731, 0, 0, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1988243781, 0, 0, 2843881797, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group2_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903777759759, group2_pathWords5, 2, [0, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords5.checked 17903777759759 = true from checked_of_cells (cells := group2_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w25854, some w489, some w342, some w14, some w7328, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, some w2289, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group2_pathWords6 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10843626033, 15729054753, 18631729953, 23211909921, 27785468465, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  31764087315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group2_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903777759767, group2_pathWords6, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords6.checked 17903777759767 = true from checked_of_cells (cells := group2_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w2038, some w70, some w38, some w616, none, none,
  none, some w2, none, none, some w2037, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w5534, some w1995, some w2892,
  some w1980, some w29809, none, none, some w17, some w349, some w15, none, some w2119, some w2975, some w1997, some w29808,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w24583, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group2_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 517095400225, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27786908705, 31764087585, 36059063073,
  39819117345, 45438370593, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764087570,
  36059063058, 39819117330, 45438370578, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2488697633, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group2_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903781954071, group2_pathWords7, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords7.checked 17903781954071 = true from checked_of_cells (cells := group2_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w18212, some w2147, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w18211, some w2146, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, none, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6419
]
private def group2_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23224492833, 27787895585, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23224492818, 27787895570, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737080165
]⟩

private def group2_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903790342679, group2_pathWords8, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords8.checked 17903790342679 = true from checked_of_cells (cells := group2_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, some w298, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w888, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w26949, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, some w26948, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, some w2599, none, some w16, some w392, none, none,
  none, none, some w510, some w406, some w484, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w10327, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group2_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28005999393, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 28005999378, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  31768265235, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27256303908, 31819706660, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793352039, 0,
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

private def group2_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903807119895, group2_pathWords9, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group2_pathWords9.checked 17903807119895 = true from checked_of_cells (cells := group2_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w11706, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w8084,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32549, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, none, none, none, some w2541,
  none, some w6518, none, none, none, some w12805, none, none, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w18617, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2506,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, some w5777, none, some w2664, none, none, none, some w17281, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6858, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group2_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581516278420, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700638861430, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700771817080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 0, 0, 0, 36344992305,
  0, 43798525521, 0, 0, 0, 19737760050, 0, 0, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344771220, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  2271562017, 0, 2844222785, 0, 0, 0, 1233610002, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309169492, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group2_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243327567, group2_pathWords10, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords10.checked 17904243327567 = true from checked_of_cells (cells := group2_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w70, none, some w11, none, none,
  none, some w2, none, some w661, none, some w69, none, some w13447, none, none, none, some w1026,
  none, none, none, some w13369, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3433, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w15754, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w25922, some w291, some w14, none, some w320, some w2541,
  some w79, some w41, none, none, some w436, some w12805, some w15, some w15039, some w328, some w903, none, some w1132,
  none, none, none, some w134, some w280, some w3528, some w27185, some w1574, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w6117, some w18617, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, none, some w918, none, none, none, none, none, none, none, some w662,
  some w35, some w29794, none, none, none, none, none, none, none, none, some w711, some w15454,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17213, some w786,
  none, none, none, some w5777, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14502, none, none, none, some w1223,
  none, none, none, none, none, none, none, none, none, some w5215
]
private def group2_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581519909650,
  0, 700438776130, 0, 0, 0, 283826948515, 0, 0, 0,
  581516282275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726960002680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13498873425, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124626, 19737760050, 23211909906, 27792789810, 31764095762,
  36344994354, 0, 45507563826, 0, 0, 0, 18630611475, 23211885075, 27792655635,
  31760468387, 36344992275, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760558372, 36344771220, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45435000167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45434885752,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 848852561, 1164413217, 0, 0, 0,
  2271562017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1233610003, 0,
  0, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196
]⟩

private def group2_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243327575, group2_pathWords11, 3, [0, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords11.checked 17904243327575 = true from checked_of_cells (cells := group2_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, none, some w1574, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w5825, none, some w474, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, none, none, some w5777, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36344992275, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344838804, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 0, 0,
  2271562017, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243327639, group2_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords12.checked 17904243327639 = true from checked_of_cells (cells := group2_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w69, none, some w7017, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w15753, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17964, none, some w2804, none, none, none, some w1421,
  none, some w141, none, none, none, some w2879, none, none, none, some w903, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w27772, none, some w1276, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1485,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9089, none, some w786,
  none, none, none, some w5777, none, some w2437, none, none, none, some w14503, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w10070,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group2_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519909650,
  0, 701530412050, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726942307960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9485912385, 0, 19737760545, 0, 0, 0, 36344932641,
  0, 45507564321, 0, 0, 0, 19737760530, 0, 0, 0,
  36344994354, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36344894100, 0, 45507564308, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739121, 0, 1164413217, 0, 0, 0,
  2271562017, 0, 2844222769, 0, 0, 0, 1233610034, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2740353172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group2_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243327759, group2_pathWords13, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords13.checked 17904243327759 = true from checked_of_cells (cells := group2_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, none, some w15631,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w10464, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w320, some w2541,
  none, none, none, none, some w950, some w1540, some w15, none, some w328, some w15170, some w124, some w88,
  none, none, none, some w134, some w3146, none, some w27352, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, none, some w4382, none, none, none, none,
  none, some w992, some w86, some w18603, none, some w29166, none, none, none, none, none, none,
  some w1022, some w90, none, some w1770, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w29263,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, some w894, none, some w12711, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w6434, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group2_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581450312005, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700639955335, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  0, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31764095762,
  36340800050, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 0,
  32367796515, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340705605, 0, 43778541893, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43798238840,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 2271559986, 0, 2839896370, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2844221765, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group2_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243328527, group2_pathWords14, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords14.checked 17904243328527 = true from checked_of_cells (cells := group2_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w70, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w69, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, some w19081,
  none, none, none, some w134, some w280, none, some w7352, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4153, some w8530, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w18603, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w19236,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w14814, none, none, none, none, none, none,
  none, none, none, some w17896
]
private def group2_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 581519909650,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 43778541890, 0, 0, 0, 18630611475, 23211885075, 0,
  32365630995, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365549140, 36340738340, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36340705605, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45435000440,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2839687527,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839680632
]⟩

private def group2_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243328535, group2_pathWords15, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords15.checked 17904243328535 = true from checked_of_cells (cells := group2_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w320, some w2541,
  none, some w13181, none, none, some w950, some w51, some w15, none, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w6895, none, some w3279, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, some w582, some w8531, none, some w1451, none, none, none, none,
  none, some w992, some w86, some w6929, some w1288, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, some w1770, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w11602,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w11213, none, none, none, none, none, none,
  none, none, none, some w12708
]
private def group2_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  0, 43795319105, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22708445715, 0,
  32367796755, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373941844, 36342178580, 0, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36341786949, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45433955960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2839622247,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839619192
]⟩

private def group2_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243329551, group2_pathWords16, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords16.checked 17904243329551 = true from checked_of_cells (cells := group2_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w134, some w280, none, some w3279, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w474, none, none, none, none,
  none, some w87, some w21, some w6929, none, some w7976, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3645, none, none, some w5777, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32367796755, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341786949, 0, 43795319109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742817, 0, 0,
  2271562017, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243329559, group2_pathWords17, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group2_pathWords17.checked 17904243329559 = true from checked_of_cells (cells := group2_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w1597, none, some w1444, some w2541,
  none, none, none, none, some w950, some w51, some w1616, none, some w1465, some w607, some w124, some w88,
  none, none, none, some w134, some w3146, none, some w2889, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w15174, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w1770, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w19234,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24000, some w12578, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24378, none, some w25539, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group2_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22708445985, 0, 32367797025, 36344992305,
  0, 0, 0, 0, 13226113170, 18630613554, 22708445970, 0, 32367797010,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 0,
  32365430115, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36342671685, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45433894520,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1983550482, 2303025938, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2302747495, 0, 2839618407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group2_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243331599, group2_pathWords18, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords18.checked 17904243331599 = true from checked_of_cells (cells := group2_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w15619, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17969, none, some w291, none, none, none, some w2541,
  none, some w29264, none, none, none, some w51, none, none, none, some w13016, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2980, none, some w4014, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, some w5777, none, some w2664, none, none, none, some w6382, none, none,
  none, some w24383, none, some w25566, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12576, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25134
]
private def group2_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580126413910, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572734577, 0, 18630611505, 0, 0, 0, 36344992305,
  0, 43798255217, 0, 0, 0, 18630613554, 0, 0, 0,
  36848431410, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36812453460, 0, 45402388052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  2271562017, 0, 2844222785, 0, 0, 0, 1098422834, 0, 0,
  0, 2303026962, 0, 2839897874, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2300671572, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737389944
]⟩

private def group2_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243360271, group2_pathWords19, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords19.checked 17904243360271 = true from checked_of_cells (cells := group2_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17969, some w5234, some w291, some w14, none, some w320, some w2541,
  some w79, some w41, none, none, some w14889, some w51, some w15, some w15008, some w328, some w13016, some w1694, some w19248,
  none, none, none, some w134, some w280, some w5532, none, some w1574, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w5263, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w11180, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12710
]
private def group2_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572734577, 15722632817, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15724799762, 18630613554, 23211909906, 27189080370, 31764095762,
  36848431410, 41390925122, 45438366002, 0, 0, 0, 18630611475, 23211885075, 27181811475,
  0, 36344992275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2735903830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839687544
]⟩

private def group2_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243360279, group2_pathWords20, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords20.checked 17904243360279 = true from checked_of_cells (cells := group2_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, none, some w291, none, none, none, some w5272,
  none, some w7988, none, none, none, some w51, none, none, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w407, none, some w474, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, some w5493, none, some w5791, none, none, none, some w6835, none, none,
  none, some w894, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17508, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group2_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 0, 18630611505, 0, 0, 0, 36848431665,
  0, 45438366257, 0, 0, 0, 18630613554, 0, 0, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946736724, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 1094359154, 0, 0,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267652884, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group2_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243393039, group2_pathWords21, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords21.checked 17904243393039 = true from checked_of_cells (cells := group2_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w291, some w14, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w134, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w474, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630611505, 23211909921, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243393047, group2_pathWords22, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords22.checked 17904243393047 = true from checked_of_cells (cells := group2_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w70, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w2745, some w3149, some w320, some w2541,
  none, none, none, none, some w950, some w51, some w2744, some w692, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w3146, some w1311, some w1166, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, none,
  none, some w8411, none, some w4325, none, none, none, none, none, none, none, some w1295,
  none, some w8463, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group2_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23207715617, 27186991665, 31764095777, 36344992305,
  0, 0, 0, 0, 13226113170, 18630613554, 23207715602, 27186993714, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 27186991635,
  31763540387, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 0,
  0, 2269750034, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844213539, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group2_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904243589647, group2_pathWords23, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords23.checked 17904243589647 = true from checked_of_cells (cells := group2_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, some w70, some w1561, some w11, none, none,
  some w10374, some w2, some w19410, none, none, some w69, some w1396, some w11773, none, none, none, some w1490,
  some w19409, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  none, some w19937, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25926, some w291, some w14, some w4570, some w320, some w2541,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18334, some w328, some w903, some w15271, some w11605,
  none, none, none, some w134, some w280, some w18332, some w4783, some w1574, some w16, some w10350, none, none,
  none, none, some w73, some w22, none, none, some w3997, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w19235, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w13172, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1760
]
private def group2_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 581519909665, 662268372865,
  728121033265, 0, 0, 251596797970, 298089816850, 371381741890, 0, 0, 581519909650,
  662255920450, 727013884210, 0, 0, 0, 298089261475, 371381651875, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726960015205, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13577316225, 18630611505, 23211909921, 27181427073, 31764095777, 36344992305,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27784358210, 31764095762,
  36344994354, 39819116850, 45438367762, 0, 0, 0, 18630611475, 23211885075, 27784268195,
  31763634195, 36344992275, 40926265875, 45438367763, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 45434898277, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43780629833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222786
]⟩

private def group2_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904245424663, group2_pathWords24, 3, [1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords24.checked 17904245424663 = true from checked_of_cells (cells := group2_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, some w279, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w11332, some w320, some w2541,
  some w6937, some w5048, none, none, some w4767, some w51, some w15, some w1224, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w26480, some w7869, some w2289, some w1574, some w4799, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11214
]
private def group2_pathWords25 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  581519354275, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27785406785, 31764095777, 36344992305,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27180378498, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211447315, 27785251235,
  31764087315, 36344992275, 39819117075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2839897986
]⟩

private def group2_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904247521807, group2_pathWords25, 3, [1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords25.checked 17904247521807 = true from checked_of_cells (cells := group2_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1228, none, some w132, some w70, none, some w464, none, none,
  some w26, some w2, some w1227, none, some w131, some w69, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w2147, some w320, some w2541,
  none, none, none, none, some w950, some w51, some w15, some w2146, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w12823, some w5535, some w1742, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group2_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27787895585, 31764095777, 36344992305,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27787895570, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211577875, 27787340195,
  31764025875, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group2_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904260104719, group2_pathWords26, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords26.checked 17904260104719 = true from checked_of_cells (cells := group2_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w299, none, some w70, none, some w464, none, none,
  some w26, some w2, none, some w298, none, some w69, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w699, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, some w8083, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w15036, some w320, some w2541,
  none, none, none, none, some w950, some w51, some w15, some w6112, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w3146, some w6904, some w27219, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w986, some w7884, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w11571, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3644, none, none, none,
  none, some w10013, none, some w3816, none, none, none, none, none, none, none, some w1295,
  none, some w5511, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group2_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638135655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27788612145, 31764095777, 36344992305,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27788614194, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 27788612115,
  31768264995, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31768257300, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 43789883478, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983061522, 0, 0, 0,
  0, 2236195602, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844082467, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group2_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904276881935, group2_pathWords27, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords27.checked 17904276881935 = true from checked_of_cells (cells := group2_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w15711, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, some w134, some w280, none, some w12934, some w1574, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w348, some w15381,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, none, some w4550, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group2_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700391380615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 18630611475, 23211885075, 0,
  32318460435, 36344992275, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774461288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group2_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904310436375, group2_pathWords28, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords28.checked 17904310436375 = true from checked_of_cells (cells := group2_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w579, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2558, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w2848,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32614, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, none, none, none, some w1333, none, some w88,
  none, none, none, some w3651, none, none, none, some w27766, none, some w176, none, none,
  none, none, none, none, none, some w18619, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1368,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w2959, none, none,
  none, some w894, none, some w7820, none, none, none, some w12476, none, none, none, some w1295,
  none, some w4558, none, none, none, none, none, none, none, some w3379, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517261460, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 702563899000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 0, 0,
  36344992530, 0, 45507564562, 0, 0, 0, 19737760275, 0, 0,
  0, 36344829075, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 36344828820, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413234, 0, 0,
  0, 2271559986, 0, 2744677970, 0, 0, 0, 1233610019, 0,
  0, 0, 2271559971, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780198543, group2_pathWords29, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords29.checked 17904780198543 = true from checked_of_cells (cells := group2_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w5536, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, some w3651, some w280, some w4778, none, some w6477, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w18619, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792790065, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  0, 36344842659, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36344828820, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 0, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780198551, group2_pathWords30, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords30.checked 17904780198551 = true from checked_of_cells (cells := group2_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w931,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w320, some w1323,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w328, some w1333, some w124, some w88,
  none, none, none, some w1173, some w6895, none, some w3279, some w12985, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w266, none, some w6522, none, none, none, none,
  none, some w773, some w86, some w18608, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, some w1770, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w29374,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w25221, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group2_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581466040645, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 31764095777, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22708445715, 0,
  32367796755, 36341631395, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36946650708, 0, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36341627205, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43910243960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2744390247,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group2_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780200463, group2_pathWords31, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords31.checked 17904780200463 = true from checked_of_cells (cells := group2_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, none, some w3279, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, none, some w10315, none, none, none, none,
  none, some w191, some w21, some w18608, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w918, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, none, some w751, none, some w25223, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group2_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 0,
  32367796755, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 0, 43774277780, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36341627205, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 0,
  2271560241, 0, 2744407585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group2_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780200471, group2_pathWords32, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords32.checked 17904780200471 = true from checked_of_cells (cells := group2_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w116, some w14, some w4994, some w320, some w1323,
  some w1299, some w29375, none, none, some w613, some w121, some w15, some w4993, some w328, some w1333, some w124, some w88,
  none, none, none, none, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w656, some w82, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w773, some w86, some w3987, none, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25222
]
private def group2_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630611745, 23211909921, 27189080625, 31764095777, 36344992545,
  41391973697, 43910522657, 0, 0, 15442793490, 18630611730, 23211909906, 27180374130, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36273629509, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2744390264
]⟩

private def group2_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780263951, group2_pathWords33, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords33.checked 17904780263951 = true from checked_of_cells (cells := group2_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4994, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w156, some w22, none, some w1285, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27189080625, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36827199060, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780263959, group2_pathWords34, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords34.checked 17904780263959 = true from checked_of_cells (cells := group2_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, none, some w70, some w443, some w19887, none, none,
  some w26, some w2, none, none, some w624, some w69, some w527, some w579, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, some w659, none, none, none, none, none, some w31, none, none,
  none, some w32615, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w11246, some w18057, some w116, some w14, some w11332, some w320, some w1323,
  some w6937, some w5048, none, none, some w613, some w121, some w15, some w1224, some w328, some w1333, some w124, some w88,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w656, some w82, none, none, some w1345, some w326, none, none, none, none,
  none, some w773, some w86, none, some w282, some w1603, none, none, none, none, none, none,
  some w832, some w90, none, some w5043, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9995, none, none, some w11214, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group2_pathWords35 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 0, 581519909665, 662272697665,
  702568364065, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519909650,
  662251595650, 702637560850, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 702563911525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496625, 15373596705, 18630611745, 23211909921, 27785406785, 31764095777, 36344992545,
  39819117105, 45438367777, 0, 0, 15442793490, 18630611730, 23211909906, 27180378498, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985254162, 0, 0, 2839897986, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group2_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904784392719, group2_pathWords35, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords35.checked 17904784392719 = true from checked_of_cells (cells := group2_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w4854, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, some w689, none, some w580, none, none, none, none, none, some w2997, none, none,
  none, none, none, none, none, none, none, none, some w3307, none, none, some w19861,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1233, some w11362, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1689, some w11361, some w360, some w124, some w88,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, none, none, none, none, none, none, none, none, none,
  some w159, some w5836, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w6499, some w19073, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10065
]
private def group2_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 700417677430, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792851505, 31769375297, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851250, 31769375042,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 43776104839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737150070
]⟩

private def group2_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853940383, group2_pathWords36, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords36.checked 17905853940383 = true from checked_of_cells (cells := group2_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w13485, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12760, some w12765, some w1501, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w1387, some w360, some w85, some w204,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, some w1196, none, none, none, none,
  none, some w87, some w21, some w5013, some w1182, some w2128, none, none, none, none, none, none,
  some w12941, some w23, none, some w1377, none, none, none, none, none, none, none, some w13017,
  some w35, some w13226, none, none, none, none, none, none, none, none, some w13076, some w15463,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group2_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727261980280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326987825, 14052521505, 18162939425, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 32373949794,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32368767270, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863939175, 41390589287, 45453873767, 0,
  0, 0, 0, 0, 0, 0, 0, 40067212920, 45453878904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group2_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942327, group2_pathWords37, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords37.checked 17905853942327 = true from checked_of_cells (cells := group2_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w3565, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w172, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, some w301,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w360, none, some w1132,
  none, none, none, some w3387, some w2073, some w368, none, some w15171, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w5013, none, some w2304, none, none, none, none, none, none,
  some w479, some w3995, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w4815, some w1161, none, none, none, none, none, none, none, none, some w711, some w19250,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215
]
private def group2_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 581525188900, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36345324306, 0, 45507563826, 0, 0, 0, 18681913875, 21783611811, 27792851475,
  0, 36341635491, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36341627541, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45450733176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196
]⟩

private def group2_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942359, group2_pathWords38, 3, [0, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group2_pathWords38.checked 17905853942359 = true from checked_of_cells (cells := group2_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w31365, none, some w32499, none, none, none, none,
  some w1252, none, none, some w31357, none, some w0, none, none, none, none, some w7, none,
  some w401, some w172, none, some w11761, none, none, none, none, none, some w4, none, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32848, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25919, some w139, some w14, some w1233, none, some w350,
  some w79, some w41, none, none, some w17, some w7850, some w15, none, some w27149, some w360, none, none,
  none, none, none, some w8473, none, some w368, some w27141, none, some w16, some w92, none, none,
  none, none, some w26566, some w22, some w622, some w1284, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w15169, some w1709, some w1676, none, none, none, none, none, none,
  some w27358, some w23, none, some w1377, none, none, none, none, none, none, none, some w27963,
  some w35, some w29826, none, none, none, none, none, none, none, none, some w28371, some w29825,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24397, none, some w3383,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 581451814210,
  0, 700456670530, 0, 0, 0, 0, 361337686435, 0, 0,
  581450357155, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 581525188900, 0, 700640102740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727261058680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494749025, 18630613553, 23211909921, 27792851505, 0, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681913650, 23211909906, 0, 31696000322,
  36345324306, 0, 0, 0, 0, 0, 18681913635, 0, 27792851475,
  31694543267, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24032711460,
  27793174820, 31769375012, 36345324324, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36340644501, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32368763670, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863881575, 41390589287, 45453816167, 0,
  0, 0, 0, 0, 0, 0, 0, 40066291320, 45453809272,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304119588, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853941271, group2_pathWords39, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords39.checked 17905853941271 = true from checked_of_cells (cells := group2_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w4029, none, some w4435, none, none,
  some w26, some w2, some w285, none, some w422, some w13367, none, some w13463, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w2928, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w11254, some w2878, some w15, some w1689, some w12899, some w360, some w124, some w88,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w11307, some w82, some w11376, some w3988, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w4584, some w90, none, some w4380, none, none, none, none, none, none, none, some w5019,
  some w113, some w4386, none, none, none, none, none, none, none, none, some w5279, some w15462,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group2_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581492626450,
  0, 701816722450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 14621955090, 18681914130, 23211909906, 27792851250, 31736812562,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 24032719380,
  27793175060, 32368898580, 36345324308, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32368763190, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41391572327, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453751928,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group2_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853944351, group2_pathWords40, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords40.checked 17905853944351 = true from checked_of_cells (cells := group2_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w13367, none, some w13463, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w689, none, some w32596, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13484, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2665, some w14, none, some w1673, some w350,
  some w6150, some w19118, none, none, some w11254, some w2878, some w15, some w1689, some w12899, some w360, some w124, some w88,
  none, none, none, some w26106, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w11307, some w82, some w11376, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, none, some w564, some w897, none, none, none, none, none, none,
  some w15114, some w90, none, some w3170, none, none, none, none, none, none, none, some w15211,
  some w113, some w15460, none, none, none, none, none, none, none, none, some w15272, some w15459,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w14822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w25581
]
private def group2_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 581492626450,
  0, 701816722450, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 581525189140, 0, 701816721940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727259952760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18681914145, 23211909921, 0, 32373957921, 36345324321,
  40926127425, 43863545121, 0, 0, 14621955090, 18681914130, 23211909906, 27792851250, 31736812562,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17487726435, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 24032719380,
  27793175060, 32368898580, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32368759350, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36863812455, 41391572327, 45453747047, 0,
  0, 0, 0, 0, 0, 0, 0, 40065185400, 45451654776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2840998420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2840859190
]⟩

private def group2_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853944463, group2_pathWords41, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group2_pathWords41.checked 17905853944463 = true from checked_of_cells (cells := group2_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w4584, some w23, none, some w3170, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w15459,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14494,
  none, none, none, some w11137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11128, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25577
]
private def group2_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45451654776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619633, 0, 0, 0,
  2309186849, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127268, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840737400
]⟩

private def group2_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853944471, group2_pathWords42, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords42.checked 17905853944471 = true from checked_of_cells (cells := group2_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w4029, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w281, some w350,
  some w1448, some w141, none, none, some w17, some w2878, some w15, some w373, some w254, some w360, none, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w5527, some w3272, some w5259, some w1284, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14494,
  none, none, none, some w12567, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581492626465, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 32373953569, 36345324321,
  40926139425, 45507564321, 0, 0, 15729124674, 18681914130, 23211909906, 27793175874, 32373957954,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27792847140, 32368898340, 36345324324, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619633, 0, 0, 0,
  2271433761, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853944599, group2_pathWords43, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords43.checked 17905853944599 = true from checked_of_cells (cells := group2_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, none, some w165, none, none, none, none,
  none, some w87, some w21, some w5013, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23554,
  none, none, none, some w751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11128, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group2_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167734305, 0, 0, 0,
  2271560241, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127268, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group2_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853946391, group2_pathWords44, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group2_pathWords44.checked 17905853946391 = true from checked_of_cells (cells := group2_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w8047, none, none, none, none,
  some w26, some w2, some w136, none, none, some w8046, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, some w833, some w31397,
  none, some w19865, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w19864, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, some w12904, some w350,
  none, none, none, none, some w1478, some w359, some w15, some w1689, some w12903, some w360, some w124, some w88,
  none, none, none, none, some w26568, some w1583, some w27361, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, none, none, none, none, none, none,
  none, some w239, some w86, some w2339, none, some w29154, none, none, none, none, none, none,
  some w1420, some w90, none, some w4380, none, none, none, none, none, none, none, some w1645,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w23323, none, none,
  some w1410, none, none, some w24305, none, none, none, none, none, none, some w23781, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group2_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581499501205, 0, 700637935765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637927815, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 31748367137, 36345324321,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27792851250, 31748367122,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 24032723235, 27792851235,
  32368902435, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 0, 43776374933, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598300225, 0, 0, 1450744369, 0, 0,
  2271582769, 0, 0, 0, 0, 0, 0, 1502045202, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group2_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853948431, group2_pathWords45, 3, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords45.checked 17905853948431 = true from checked_of_cells (cells := group2_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w4854, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w4414,
  none, none, none, none, none, none, none, none, some w34, some w31316, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32478, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26085, some w14904, some w14, some w1233, some w11362, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1689, some w11361, some w360, some w124, some w88,
  none, none, none, some w7307, some w767, some w368, none, some w27976, some w16, some w29840, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w343, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w29147, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17620, some w7824, none, none, none, none, none, none, none, none,
  none, some w14751
]
private def group2_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580425853270, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700417795480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15725916737, 17840839217, 23211909921, 27792851505, 31769375297, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851250, 31769375042,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851475,
  0, 36866302995, 40926265875, 45456237587, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 41390601812, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776112217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2504077944,
  2840859256, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735896153
]⟩

private def group2_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854005791, group2_pathWords46, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords46.checked 17905854005791 = true from checked_of_cells (cells := group2_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w6560, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w31309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32566, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25843, none, none, none, some w1025, none, some w350,
  none, some w29299, none, none, none, none, none, some w1043, none, some w360, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8621,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23358, none, none,
  none, some w149, none, some w250, none, some w2165, none, none, none, none, none, some w312,
  none, some w1021, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w14764, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group2_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 581525189650,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580378667350, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 701172770200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575520577, 0, 0, 0, 27792851745, 0, 36345324321,
  0, 43827955489, 0, 0, 0, 0, 0, 27792851730, 0,
  36345324306, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663311409, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 1737073426,
  0, 2271560466, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2737277270, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group2_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854005807, group2_pathWords47, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords47.checked 17905854005807 = true from checked_of_cells (cells := group2_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w344,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w11330, none, some w350,
  some w1299, some w8606, none, none, some w436, some w51, some w15, some w1689, none, some w360, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w6502, some w6183, none, none, none, none,
  none, some w400, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w479, some w90, some w774, some w2903, none, none, none, none, none, none, none, some w662,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w711, some w5871,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12450, none, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, some w11087, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group2_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27686245697, 0, 36345324321,
  41391973697, 43796436289, 0, 0, 15729124626, 18630613554, 23211909906, 27792851250, 0,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 41391973652, 45456237332, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826644594, 0, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  1704489491, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group2_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854005839, group2_pathWords48, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords48.checked 17905854005839 = true from checked_of_cells (cells := group2_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w2533, none, some w2493, none, some w350,
  none, none, none, none, none, some w51, none, some w1689, none, some w360, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w6137, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23355, none, some w11056,
  none, some w149, none, some w24402, none, none, none, none, none, some w6835, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, some w14652, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group2_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18563504689, 0, 27153439281, 0, 36345324321,
  0, 0, 0, 0, 0, 18630613554, 0, 27792851250, 0,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36866302740, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 660970033, 0, 1167618609, 0, 1737073441, 0,
  2304143921, 0, 0, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 2304143892, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group2_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854005903, group2_pathWords49, 2, [0, 1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords49.checked 17905854005903 = true from checked_of_cells (cells := group2_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w689, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w350,
  some w1299, some w141, none, none, none, some w51, some w15, some w1689, some w851, some w360, some w124, some w142,
  none, none, none, some w7307, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w3652, some w12877, some w1332, some w6137, some w684, some w29324, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w3851, some w5871,
  none, none, none, none, none, none, none, none, none, some w4383, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23484, none, some w12525,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w6075,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group2_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 581525189140, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36345324321,
  41391973697, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32373953554,
  36345324306, 40926265650, 45507564306, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27792847380, 31769375252, 36866302740, 40926261780, 43848856084, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094031474, 0, 1737052946,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2740351508, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group2_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854006031, group2_pathWords50, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group2_pathWords50.checked 17905854006031 = true from checked_of_cells (cells := group2_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w636, none, some w9447, none, some w50, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w689, none, some w19877, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w19629, none, some w19876,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w19874, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w11330, none, some w350,
  some w1299, some w8606, none, none, some w18067, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w8473, some w767, some w1583, none, some w18684, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w3544, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, some w5851, some w929, none, none, none, none, none, none,
  some w18404, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w19099, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w7837, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group2_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 581452536370,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581525189140, 0, 700742981140, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580418884630, 0, 700742980630, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700740355480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27686245697, 0, 36345324321,
  41391973697, 43796436289, 0, 0, 15725762162, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913635, 22567946659, 27792851235,
  0, 36863829795, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 40921929300, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41391972677, 45507293509, 0, 0, 0,
  0, 0, 0, 30663070742, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796272217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2844205846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group2_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854006799, group2_pathWords51, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords51.checked 17905854006799 = true from checked_of_cells (cells := group2_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w13367, none, some w13463, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w32589, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w31310, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, none, none, none,
  none, none, none, none, none, none, some w2268, some w13484, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, some w17965, none, some w2665, none, none, none, some w350,
  none, some w29331, none, none, none, some w2878, none, none, none, some w360, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3163, none, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w19254,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23359, none, some w11056,
  none, none, none, some w9137, none, some w244, none, none, none, some w17268, none, none,
  none, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17555, none, some w14822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group2_pathWords52 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 581492626450,
  0, 701816722450, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 701784158740, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 580378794550, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 727259952760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9503806785, 0, 18681914145, 0, 0, 0, 36345324321,
  0, 43861509921, 0, 0, 0, 18681914130, 0, 0, 0,
  36345324306, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36946997780, 0, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45455970936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663311921, 0, 1167618609, 0, 0, 0,
  2309187361, 0, 2844222241, 0, 0, 0, 1167619634, 0, 0,
  0, 2271559986, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127508, 0, 2840998420, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group2_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854009871, group2_pathWords52, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords52.checked 17905854009871 = true from checked_of_cells (cells := group2_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w27656, none, some w6171, none, none, none, none, none, none, none, some w1355,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w1449, some w19254,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11056,
  none, none, none, some w9137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11128, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25588
]
private def group2_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36276902454, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45455970936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618609, 0, 0, 0,
  2309187361, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127268, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840998520
]⟩

private def group2_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854009879, group2_pathWords53, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group2_pathWords53.checked 17905854009879 = true from checked_of_cells (cells := group2_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w350,
  none, some w1037, none, none, none, some w51, some w15, some w12861, some w1270, some w360, some w1091, some w88,
  none, none, none, none, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w201, some w9230, some w1332, some w8544, some w5035, some w9397, none, none, none, none,
  none, some w146, some w86, none, none, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w200,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w234, some w15461,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17267, none, some w14544,
  none, none, none, some w10087, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group2_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36345324321,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27710280722, 32373937234,
  36345324306, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27271836180, 31769375252, 36866306580, 41397146132, 45456241172, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453747064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1167618834, 0, 1704489746,
  0, 0, 0, 2841015058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group2_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854071439, group2_pathWords54, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group2_pathWords54.checked 17905854071439 = true from checked_of_cells (cells := group2_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w4409, none, some w19866,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13451, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, none, none, some w202, some w4573, none, some w4589,
  none, none, none, none, none, none, some w203, some w4997, none, some w4588, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, some w2601, none, none, none, none, none, none, none, none,
  none, some w90, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w17337, some w149, none, some w12582, none, none, none, none, none, none, some w23780, some w312,
  none, some w12581, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23871, none, some w1686, none, none, none, none,
  none, none, none, none, none, some w6857
]
private def group2_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580929169750, 0, 700638005590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637996440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 0, 0, 22675039009, 27721835297, 0, 36311769889,
  0, 0, 0, 0, 0, 0, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 36946659173, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1502036529, 1737073441, 0,
  2304144417, 0, 0, 0, 0, 0, 0, 1502036274, 1737073426,
  0, 2304144402, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1732328085, 0, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309166166
]⟩

private def group2_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854202399, group2_pathWords55, 2, [0, 1, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords55.checked 17905854202399 = true from checked_of_cells (cells := group2_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1392, none, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w1025, some w3398, some w18689,
  some w80, some w19258, none, none, some w17, some w4770, some w203, some w1043, none, some w18688, some w85, some w19257,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w96, some w23, none, some w7420, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w25154, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27792851745, 31769375777, 36866310945,
  40926266145, 45456245537, 0, 0, 15729124674, 19165455122, 22675038994, 27792851730, 0,
  36866310930, 40926266130, 45456245522, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2739374422, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854202423, group2_pathWords56, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group2_pathWords56.checked 17905854202423 = true from checked_of_cells (cells := group2_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, none, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, none,
  none, none, none, some w522, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w7401, some w29118, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w159, some w23, some w8581, some w7420, none, none, none, none, none, none, none, some w5275,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w1684, none, some w2661, none, none,
  none, none, none, none, none, some w1787, none, some w631, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group2_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390593652, 43774220404, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390593142, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1704603940, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group2_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854202519, group2_pathWords57, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group2_pathWords57.checked 17905854202519 = true from checked_of_cells (cells := group2_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, some w281, some w4589,
  some w4372, some w1335, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, some w1348,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w29819,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4749, none, some w2067, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491, none, some w25579, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25580
]
private def group2_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 32373953569, 36311769889,
  41395057697, 45507433249, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 45507433234, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45452698744,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737052961, 0,
  2309182497, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2840798326, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840798328
]⟩

private def group2_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854202647, group2_pathWords58, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group2_pathWords58.checked 17905854202647 = true from checked_of_cells (cells := group2_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w3565, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w31347, none, some w3729,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w32450, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w25827, some w6091, some w4771, some w202, some w4573, some w6463, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, none,
  none, none, none, some w26247, some w3056, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, some w6961, none, none, none, none,
  none, some w87, some w21, some w4358, some w3679, some w7967, none, none, none, none, none, none,
  some w27110, some w27682, none, some w7420, none, none, none, none, none, none, none, some w2502,
  some w2024, some w1161, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w29120, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17337, some w149, none, some w12582, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14549, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group2_pathWords59 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580988317990, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700388427160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10322549297, 15725917217, 19165455137, 22675039009, 27721835297, 31713499697, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 19202925075, 23123691939, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946732869, 41390597957, 43774146709, 0, 0, 0,
  0, 0, 0, 31232504102, 36311769894, 0, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774276697, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502036529, 1737073441, 0,
  2304144417, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1732393621, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group2_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854204439, group2_pathWords59, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords59.checked 17905854204439 = true from checked_of_cells (cells := group2_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w4029, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32857, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w202, some w4573, none, some w27967,
  none, some w29834, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, none, some w1066, none, some w475, none, none, none, none, none, none,
  none, some w23, none, some w1923, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29837,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17338, some w149, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5769, none, some w2429, none, some w4758, none, none,
  none, none, none, none, none, some w17552, none, some w9174, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581492626465, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727295534200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22675039009, 27721835297, 0, 36864221985,
  0, 45454156577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 0, 36946724709, 0, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45455975544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1502044961, 1737073441, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672054597, 0, 2271416901, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 2303992118, 0, 2840863030, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854206487, group2_pathWords60, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords60.checked 17905854206487 = true from checked_of_cells (cells := group2_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w499, none, none, none, none,
  some w26, some w2, none, some w83, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w13451, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12747, some w130, some w4771, some w202, some w4573, none, some w4589,
  some w1299, some w8606, none, none, some w11256, some w4770, some w203, some w4997, none, some w4588, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w13019, some w123, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w343, some w6183, none, none, none, none,
  none, some w239, some w86, some w1692, some w1948, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w11569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w11178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group2_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637996440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804417, 15729124673, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  41391973697, 43796436289, 0, 0, 15725917202, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36866310435, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 41390601812, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650949, 41391572837, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789874777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2735895638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group2_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854267919, group2_pathWords61, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords61.checked 17905854267919 = true from checked_of_cells (cells := group2_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, none, some w4589,
  some w418, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, none,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6047, none, some w24395, none, some w25585, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w17905, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group2_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  41397146657, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704489761, 0,
  2304013089, 0, 2840884001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2840863606, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group2_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854333463, group2_pathWords62, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords62.checked 17905854333463 = true from checked_of_cells (cells := group2_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w11362, some w350,
  some w79, some w41, none, none, some w1477, some w273, some w15, some w303, some w11361, some w360, some w124, some w88,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w1582, some w12869, some w1332, some w12983, none, none, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w4380, none, none, none, none, none, none, none, some w1552,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14550,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group2_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31769375297, 36345324321,
  40926265905, 45507564577, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31769375042,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207764,
  27742843412, 31769375252, 36332778004, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1733927698,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group2_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464543, group2_pathWords63, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords63.checked 17905854464543 = true from checked_of_cells (cells := group2_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch17 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group2_seed0, group2_seed1, group2_seed2, group2_seed3, group2_seed4, group2_seed5, group2_seed6, group2_seed7, group2_seed8, group2_seed9, group2_seed10, group2_seed11, group2_seed12, group2_seed13, group2_seed14, group2_seed15, group2_seed16, group2_seed17, group2_seed18, group2_seed19, group2_seed20, group2_seed21, group2_seed22, group2_seed23, group2_seed24, group2_seed25, group2_seed26, group2_seed27, group2_seed28, group2_seed29, group2_seed30, group2_seed31, group2_seed32, group2_seed33, group2_seed34, group2_seed35, group2_seed36, group2_seed37, group2_seed38, group2_seed39, group2_seed40, group2_seed41, group2_seed42, group2_seed43, group2_seed44, group2_seed45, group2_seed46, group2_seed47, group2_seed48, group2_seed49, group2_seed50, group2_seed51, group2_seed52, group2_seed53, group2_seed54, group2_seed55, group2_seed56, group2_seed57, group2_seed58, group2_seed59, group2_seed60, group2_seed61, group2_seed62, group2_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
