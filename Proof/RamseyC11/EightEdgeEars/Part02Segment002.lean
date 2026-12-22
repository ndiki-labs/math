module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment001


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group3_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1025, some w3398, some w350,
  some w80, some w973, none, none, some w17, some w273, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w5770, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w11120, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group3_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1733927713, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2270798628, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group3_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464567, group3_pathWords0, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group3_pathWords0.checked 17905854464567 = true from checked_of_cells (cells := group3_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w274, some w14, some w302, some w1572, some w350,
  none, some w1037, none, none, some w1477, some w273, some w15, some w303, some w1270, some w360, some w124, some w88,
  none, none, none, some w11258, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w1582, some w12869, some w1332, some w12983, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w3166, some w3170, none, none, none, none, none, none, none, some w1552,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w14550,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w10100,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group3_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18648507169, 23211909921, 27238441761, 32373941569, 36345324321,
  0, 45507564081, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373937234,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17487595939, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23498207764,
  27742843412, 31769375252, 36332778004, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41391572342, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1733927698,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2844217876, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group3_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464655, group3_pathWords1, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords1.checked 17905854464655 = true from checked_of_cells (cells := group3_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w350,
  some w79, some w141, none, none, some w17, some w273, some w15, some w303, none, some w360, none, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w3272, some w622, some w4591, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w4749, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group3_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27792847140, 31769375012, 36332777764, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737052961, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group3_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854464791, group3_pathWords2, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords2.checked 17905854464791 = true from checked_of_cells (cells := group3_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w10289, some w6961, none, none, none, none,
  none, some w87, some w21, some w6483, none, some w6512, none, none, none, none, none, none,
  some w96, some w27709, some w1250, some w1377, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w14856,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12744
]
private def group3_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 41390597972, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 0, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36332777766, 41390589302, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844218916, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844218406
]⟩

private def group3_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854466583, group3_pathWords3, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords3.checked 17905854466583 = true from checked_of_cells (cells := group3_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w414, some w4771, some w202, some w4573, none, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, none,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w7420, none, none, none, none, none, none, none, some w286,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w1684, none, some w11120, none, none,
  none, none, none, none, none, some w14549, none, some w631, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group3_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15729120289, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1704603940, 0, 2270798628, 0, 0, 0, 0, 0,
  0, 0, 1732393621, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group3_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854726679, group3_pathWords4, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group3_pathWords4.checked 17905854726679 = true from checked_of_cells (cells := group3_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w4193, some w627, some w1392, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w15758, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w15757,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w1619, some w360, some w85, some w204,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w15274, some w15464, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w15273, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group3_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444567231025, 508219267105, 581525189665, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 727300186420, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727261980790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 31763704194,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40105419060, 45456261684, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40067213430, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group3_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858134583, group3_pathWords5, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords5.checked 17905858134583 = true from checked_of_cells (cells := group3_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w172, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w1233, some w15093, some w350,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w1413, some w360, some w4613, some w1132,
  none, none, none, some w6094, none, some w368, some w2255, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w282, none, none, none, none, none, none, none,
  some w479, some w23, none, some w29818, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group3_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 581525188900, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27792851505, 32250370609, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36345324306, 41390794626, 45507563826, 0, 0, 0, 17858714019, 0, 27792851475,
  31760484771, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 45450733686, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group3_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858134615, group3_pathWords6, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords6.checked 17905858134615 = true from checked_of_cells (cells := group3_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w1233, some w281, some w350,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w29821, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w4749, none, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group3_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27792851505, 32373953569, 36345324321,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45452699766, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737052961, 0,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874134
]⟩

private def group3_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858134807, group3_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords7.checked 17905858134807 = true from checked_of_cells (cells := group3_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w4193, some w143, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  some w72, some w172, some w62, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w248, some w6130, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w5013, some w282, some w6512, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, none, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9177
]
private def group3_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444567231025, 508218087985, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  517982987860, 581525188900, 662249698900, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  31763630499, 36341832099, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 41390606181, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  0, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841016356
]⟩

private def group3_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858136599, group3_pathWords8, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords8.checked 17905858136599 = true from checked_of_cells (cells := group3_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, some w30629,
  none, some w172, some w62, some w32503, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w31241, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4983, some w139, none, some w1233, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w26135, none, some w368, none, none, none, some w5049, none, none,
  none, none, none, some w22, none, none, none, some w10352, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1390, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23397, some w1281,
  none, some w149, none, none, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, some w23823, none, none,
  none, some w11216, none, none, none, none, none, some w1684, none, none, none, some w25589,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14753
]
private def group3_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436378630180,
  0, 581525188900, 662249698900, 700472203300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 559513481590, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15725918241, 18630613553, 0, 27792851505, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 17860749075, 0, 27792851475,
  0, 0, 0, 45456261651, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 45456233252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 847861361, 1164411441, 0, 1737073441, 0,
  0, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  1698858771, 0, 0, 0, 2841014563, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2841014564, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735901014
]⟩

private def group3_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858167319, group3_pathWords9, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords9.checked 17905858167319 = true from checked_of_cells (cells := group3_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w26208, some w14, some w6111, some w15093, some w350,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w1921, some w2901, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w1376, some w29841,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9164
]
private def group3_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18683754529, 23211909921, 27710280737, 32250370609, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 40837019220, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45456240936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742559830
]⟩

private def group3_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858265623, group3_pathWords10, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group3_pathWords10.checked 17905858265623 = true from checked_of_cells (cells := group3_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w31242, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w32471, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, some w260, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w1284, some w584, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w3288, some w3411, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29139, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w17490, some w24791, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, some w12662, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867, some w25592, none, none, none, none, none, none, none, none,
  none, some w25128
]
private def group3_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 559543589425, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 700390659700, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 662249698390, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774407769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2182326612, 2586912884, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 2737337430, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864,
  2841015336, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737337433
]⟩

private def group3_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858396695, group3_pathWords11, 2, [3, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords11.checked 17905858396695 = true from checked_of_cells (cells := group3_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w414, some w274, some w14, some w302, some w15093, some w350,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w29142, none, none, none, none, none, none, none, some w286,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w5770, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group3_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15729120289, 18648507169, 23211909921, 27238441761, 32250370609, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774416246, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1733927713, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group3_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858658839, group3_pathWords12, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group3_pathWords12.checked 17905858658839 = true from checked_of_cells (cells := group3_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, none, some w1561, some w11, none, none,
  none, some w2, none, some w30684, none, none, some w1396, none, none, none, none, some w30196,
  none, some w30682, some w1528, none, none, some w0, none, none, none, none, some w7, some w8673,
  none, some w172, some w598, some w32861, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w32849,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, none, some w139, some w14, some w1233, none, some w350,
  some w79, some w41, none, none, some w7306, some w51, some w15, none, some w27286, some w360, none, some w29844,
  none, none, none, none, none, some w368, some w27279, none, some w16, some w29842, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w28389, some w29843, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w28372, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24593, some w7284,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25075
]
private def group3_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 444549731650, 0, 0,
  662255920450, 0, 0, 0, 0, 283878250915, 0, 444548274595, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444548229460,
  0, 581525188900, 662265427540, 727300182820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727261059190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 0, 18630613553, 23211909921, 27792851505, 0, 36345324321,
  40926265905, 45507564577, 0, 0, 15725918226, 18630613554, 23211909906, 0, 32232871234,
  36345324306, 0, 45456261426, 0, 0, 0, 0, 0, 27792851475,
  32231414179, 0, 40926265875, 45456261411, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 40105415460, 45456261412, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066291830, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588452, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736289369
]⟩

private def group3_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905856037399, group3_pathWords13, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords13.checked 17905856037399 = true from checked_of_cells (cells := group3_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2223, none, some w4855, some w38, some w11, none, none,
  some w26, some w2, some w285, some w7450, none, some w4854, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2231,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w17, some w51, some w15, some w1689, some w9263, some w360, some w124, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w8510, some w3988, some w8567, some w10353, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w4172, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group3_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444590543905, 0, 581525189185, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444590543890, 0, 581525188930,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27792851250, 32273683474,
  36345324306, 40926265650, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769244180, 36345324308, 40105423380, 45456261908, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40066168950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group3_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862328863, group3_pathWords14, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords14.checked 17905862328863 = true from checked_of_cells (cells := group3_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w7450, none, none, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w30698,
  none, some w689, some w2842, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11774,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w18339, some w1572, some w350,
  some w1727, some w2302, none, none, none, some w51, some w15, some w1689, some w9263, some w360, some w124, some w2397,
  none, none, none, none, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8510, some w3988, some w8567, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w13075, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w24597, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w25220,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group3_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444590543380,
  0, 581525189140, 662372241940, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27786908961, 32373941569, 36345324321,
  41398265121, 45456261921, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32273683474,
  36345324306, 40926265650, 45456261906, 0, 0, 0, 0, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31769244180, 36345324308, 40105423380, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40065185910, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2506588946, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2743685652, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group3_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862328975, group3_pathWords15, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group3_pathWords15.checked 17905862328975 = true from checked_of_cells (cells := group3_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w18339, some w5257, some w350,
  some w1727, some w2302, none, none, some w17, some w51, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14543, none, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group3_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27786908961, 32273683489, 36345324321,
  41398265121, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704472868, 0, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group3_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862328983, group3_pathWords16, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords16.checked 17905862328983 = true from checked_of_cells (cells := group3_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w59, some w4029, some w38, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w27170, some w350,
  some w79, some w2302, none, none, some w17, some w2878, some w15, some w6457, some w254, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, some w3285, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w5019,
  some w170, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9174
]
private def group3_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 517983327265, 581492626465, 662372242465,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31734715425, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18681914130, 23211909906, 27786908994, 32373957954,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 40105423140, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 40853718375, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2840863030
]⟩

private def group3_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862332951, group3_pathWords17, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords17.checked 17905862332951 = true from checked_of_cells (cells := group3_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w7450, none, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w19480,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w19618, some w2185, some w506,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17994, some w130, some w18112, some w14, some w18304, none, some w350,
  some w5024, some w2302, none, none, none, some w51, some w15, some w1689, some w9263, some w360, some w124, some w2397,
  none, none, none, some w18074, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w18237, some w82, some w8510, some w6137, some w8567, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, some w3289, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w18549,
  some w657, some w19125, none, none, none, none, none, none, none, none, some w337, some w13227,
  none, none, none, none, none, none, none, none, none, some w19123, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23850, none, none, none, some w14823,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group3_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436379087380,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 565481575030, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10607039809, 15729124673, 18683758369, 23211909921, 27273692961, 0, 36345324321,
  40855102785, 45456261921, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32273683474,
  36345324306, 40926265650, 45456261906, 0, 0, 0, 17489615235, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 24062226964,
  27793175060, 31769244180, 36866302740, 40105423380, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41398247749, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35342598439, 40854701415, 43898978599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45456236856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896673369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704473108, 0, 0, 0, 2841014804, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group3_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862394383, group3_pathWords18, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords18.checked 17905862394383 = true from checked_of_cells (cells := group3_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w19619, some w38, some w19886, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w19948, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17980, some w18054, some w18141, some w202, some w18324, some w5257, some w4589,
  some w79, some w19252, none, none, some w17, some w18140, some w203, some w18323, none, some w4588, some w267, some w19251,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w5874, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w18825, some w19256,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group3_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 565481731105, 662372242465,
  702383813665, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727299924280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775025, 15189046305, 19165446945, 22675039009, 27721827105, 32273683489, 36311769889,
  40926265905, 45454164769, 0, 0, 15729124674, 19165446930, 22675038994, 27721827090, 0,
  36311769874, 41398265154, 45454164754, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45503104869, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40105156920, 45456245304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group3_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862590999, group3_pathWords19, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords19.checked 17905862590999 = true from checked_of_cells (cells := group3_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w5257, some w350,
  some w2343, some w2302, none, none, some w17, some w273, some w15, some w303, none, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w432, some w26833, some w3532, some w4591, some w3285, some w29850, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w17372, none, none, none, some w25595, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w25596,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group3_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32273683489, 36345324321,
  41398260769, 45456261921, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742712100, 31769243940, 36332777764, 40105423140, 45457355044, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1733919521, 0,
  0, 0, 2841084705, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2841084708, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group3_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905862853143, group3_pathWords20, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords20.checked 17905862853143 = true from checked_of_cells (cells := group3_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w17, some w51, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w10026, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14677, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12663
]
private def group3_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2506588961, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588964, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737337945
]⟩

private def group3_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905866523159, group3_pathWords21, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords21.checked 17905866523159 = true from checked_of_cells (cells := group3_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w296, some w2554, some w132, some w4855, none, some w11, none, none,
  some w26, some w2355, some w285, some w2553, some w131, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w9498, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, some w124, some w88,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, none, none, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w13176, none, none, none, none, none, none, none, some w268,
  some w113, some w19075, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w15384, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9121, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group3_pathWords22 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371390558785, 444602098465, 508224447265, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 311223231250, 371390558530, 444602098450, 508224447250, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638074215, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 43789879638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776513383, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776505433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985585938, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group3_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870717471, group3_pathWords22, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords22.checked 17905870717471 = true from checked_of_cells (cells := group3_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w78, some w2554, some w132, some w1392, none, some w13, none, none,
  none, some w2355, none, some w2553, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7852, some w14, some w1025, some w18443, some w350,
  some w80, some w41, none, none, some w17, some w5521, some w15, some w1043, some w18442, some w360, some w85, some w204,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23852,
  some w14601, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords23 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371390559265, 444602098465, 508224447265, 581525189665, 0,
  728121033505, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451451953, 23211909921, 27792851745, 31769248545, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27792851730, 31769248530,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1704477458,
  2023047954, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870717495, group3_pathWords23, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group3_pathWords23.checked 17905870717495 = true from checked_of_cells (cells := group3_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, some w172, some w3439, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w522, none, some w368, some w6121, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w8584, some w7415, none, none, none, none,
  none, some w146, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w6170, none, none, none, none, none, none, none, some w200,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w14843
]
private def group3_pathWords24 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 581525188900, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 17807411619, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009831
]⟩

private def group3_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870717591, group3_pathWords24, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords24.checked 17905870717591 = true from checked_of_cells (cells := group3_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, some w2466, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w32844,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w141, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, some w6947, some w142,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w28367, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11090, some w3954, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12545, none, none, some w10095, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords25 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 662320940065,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727243180150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 41395058754, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40048412790, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736725281, 1985585953,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 0, 0, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870717719, group3_pathWords25, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords25.checked 17905870717719 = true from checked_of_cells (cells := group3_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w30094, some w1, some w2356, some w133, some w2554, some w132, some w3565, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w31030, none, none, some w301,
  none, none, none, none, none, none, none, some w31272, some w2464, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w32453, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w5520, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w6121, some w6130, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w4609, some w6961, none, none, none, none,
  none, some w87, some w21, some w5013, some w5850, some w4820, none, none, none, none, none, none,
  some w27312, some w27574, some w882, some w6170, none, none, none, none, none, none, none, some w27575,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w29238, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords26 : PathTable 10 := ⟨#[
  0, 165226584625, 251665994785, 311223231265, 361422690865, 444602098465, 508224447265, 581469313585, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 516563808550, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 568439542375, 662249559175, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388443225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18681913905, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  31769248275, 36341832099, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390598020, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32285238054, 35527471398, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 35527471719, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795317849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870719511, group3_pathWords26, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords26.checked 17905870719511 = true from checked_of_cells (cells := group3_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w30483, some w2554, some w132, some w4029, none, some w32856, none, none,
  none, some w2355, none, some w2553, some w131, none, none, some w32855, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, none, none, none, some w245, some w3834, none,
  none, some w1750, none, none, none, none, none, some w258, some w4344, none, none, some w1749,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4584, none, none, some w6170, none, none, none, none, none, none, none, none,
  none, some w4386, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23333, none, none,
  none, some w149, some w3955, none, none, some w244, none, none, none, none, none, some w312,
  some w8404, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17465, none, none, some w9174, none, none, none, none,
  none, none, none, none, none, some w11215
]
private def group3_pathWords27 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 384993559585, 444602098465, 508224447265, 581492626465, 0,
  727267631905, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 727267631890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 0, 0, 0, 27188110113, 32285238049, 0,
  0, 45504357153, 0, 0, 0, 0, 0, 27188110098, 32285238034,
  0, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32368763190, 0, 0, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612980273, 0, 0, 0, 1737073441, 2017813281,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 1737073426,
  2017813266, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023047734, 0, 0, 2840863030, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2840863591
]⟩

private def group3_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870721559, group3_pathWords27, 2, [0, 1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords27.checked 17905870721559 = true from checked_of_cells (cells := group3_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w2356, some w6537, some w2554, some w132, some w499, none, some w4440, none, none,
  some w26, some w2355, none, some w2553, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, some w31260, none, some w3330, none, none, none, none, some w27, some w15555,
  none, some w689, none, some w19854, none, none, none, none, none, some w31, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w34, some w15618, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, some w9498, none, none,
  none, none, none, none, none, none, some w1494, some w32859, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w774, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28385, some w29839,
  none, none, none, none, none, none, none, none, none, some w15380, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, some w11190, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24591, some w7816, none, none, none, none, none, none, none, none,
  none, some w25123
]
private def group3_pathWords28 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 311223231265, 371283630145, 444602098465, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 311223231250, 0, 444602098450, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  567245429155, 0, 728069730835, 0, 0, 0, 0, 371390558740, 436378609540,
  0, 581525189140, 0, 700389415300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 568439542390, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700638074215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 727299797320, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40105029960, 45456236872,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774346329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 2737275990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2506563912,
  2737268040, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737275993
]⟩

private def group3_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870782991, group3_pathWords28, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords28.checked 17905870782991 = true from checked_of_cells (cells := group3_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w3701, some w2554, some w132, some w31264, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w15555,
  none, some w172, none, some w19854, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w15618, some w1513, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w17995, some w18068, some w18148, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w18147, some w3057, some w368, some w6121, some w27566, some w16, some w19253, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, some w2080, some w734, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w18555,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w15380, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17395, none, none, some w2206, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords29 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371284548145, 444602098465, 508224447265, 567596653105, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436378609540,
  0, 581525188900, 0, 700389415300, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 568439542390, 662249636950, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10607761969, 15725791009, 19484013105, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 19484013075, 23205284259, 27792851475,
  31769248275, 35474790819, 40926265875, 45454225939, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390602309, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 35527471399, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774346329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1913891158, 0, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870782999, group3_pathWords29, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords29.checked 17905870782999 = true from checked_of_cells (cells := group3_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w2306, some w2554, some w132, some w107, none, some w1516, none, none,
  none, some w2355, none, some w2553, some w131, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w32860, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w25804, none, none, none, some w245, some w3834, none,
  none, some w29836, none, none, none, none, none, some w258, some w4344, none, none, some w29835,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w523, none, none, none, none, none, none, none, none,
  none, some w6517, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12444, none, none,
  none, some w4966, some w3954, none, none, some w3266, none, none, none, none, none, some w6842,
  some w9121, none, none, some w10087, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23961, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w17904
]
private def group3_pathWords30 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371307676705, 444602098465, 508224447265, 591152960545, 0,
  728069731105, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727299854920, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9807685425, 0, 0, 0, 27188110113, 32285238049, 0,
  0, 45454226209, 0, 0, 0, 0, 0, 27188110098, 32285238034,
  0, 0, 45454226194, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609847089, 0, 0, 0, 1699246881, 1985585953,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 1699246866,
  1985585938, 0, 0, 2841015058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1940489302, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2840863031
]⟩

private def group3_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870848535, group3_pathWords30, 2, [0, 1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords30.checked 17905870848535 = true from checked_of_cells (cells := group3_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w1301, some w2554, some w132, some w31275, none, some w11, none, none,
  none, some w2355, some w1300, some w2553, some w131, some w31274, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, none, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4573, some w3834, some w4589,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w6170, none, none, none, none, none, none, none, some w115,
  none, some w6517, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w23971, some w17501, none, some w12713, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17399, some w1140, none, some w7285, none, none, none, none,
  none, none, none, some w4753, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords31 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371322364705, 444602098465, 508224447265, 568921269025, 0,
  728121033265, 0, 0, 0, 311223231250, 371322364690, 444602098450, 508224447250, 568921269010,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27721835297, 32285238049, 36311769889,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1952031521,
  2220466977, 0, 2841015329, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1948494166, 2309170262, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905870979607, group3_pathWords31, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords31.checked 17905870979607 = true from checked_of_cells (cells := group3_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, some w185, some w1986, some w32428,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w25802, some w414, some w26267, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w26266, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w6156, some w5857, none, none, none, none, none, none, none, some w286,
  some w35, some w29110, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5770, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12660
]
private def group3_pathWords32 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249441110, 700386415990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805601329, 15729120289, 19450667809, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19450667794, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774150999, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733927713, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737080150
]⟩

private def group3_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905871241751, group3_pathWords32, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords32.checked 17905871241751 = true from checked_of_cells (cells := group3_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  some w30943, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w1163, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w6121, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14589, none, none, some w25041, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords33 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  508310000260, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31769248275, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015603030, 0, 0, 2735899734, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905874911767, group3_pathWords33, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords33.checked 17905874911767 = true from checked_of_cells (cells := group3_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, some w38, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w2302, none, none, some w17, some w5521, some w15, some w258, some w4344, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w2737, none, none, some w25586, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords34 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985250081,
  0, 0, 2840888097, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905879106071, group3_pathWords34, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group3_pathWords34.checked 17905879106071 = true from checked_of_cells (cells := group3_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w30721, some w2907, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, some w30720, some w2834, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w1332, some w3988, none, none, none, none, none, none,
  none, some w239, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3052,
  none, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14756
]
private def group3_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444623106625, 508292641345, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444623106370, 508292641090, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1703518994,
  0, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736019574
]⟩

private def group3_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494687, group3_pathWords35, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords35.checked 17905887494687 = true from checked_of_cells (cells := group3_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w11677, some w440, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1025, some w275, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w289, some w360, some w85, some w204,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, some w9125, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750
]
private def group3_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444623107105, 508292641825, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 2023047969,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862
]⟩

private def group3_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494711, group3_pathWords36, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords36.checked 17905887494711 = true from checked_of_cells (cells := group3_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4575, some w275, some w350,
  none, some w1037, none, none, none, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, none, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w201, some w986, some w1332, some w3988, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w2151, some w2081, none, none, none, none, none, none, none, some w200,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group3_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27256304148, 31769375252, 36345324308, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41390594166, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group3_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494799, group3_pathWords37, 3, [1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords37.checked 17905887494799 = true from checked_of_cells (cells := group3_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w141, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w4749, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11188
]
private def group3_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1737052961, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737068150
]⟩

private def group3_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887494935, group3_pathWords38, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group3_pathWords38.checked 17905887494935 = true from checked_of_cells (cells := group3_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1543, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, some w757, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25831, some w26086, some w5520, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w3659, some w6130, some w16, some w29851, none, none,
  none, none, some w73, some w406, some w622, some w1284, some w6946, some w6511, none, none, none, none,
  none, some w87, some w21, some w5013, some w4610, some w6512, none, none, none, none, none, none,
  some w27324, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w27610,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29123, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, none, some w25597, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25598
]
private def group3_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 507415927345, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 662249568340, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326743601, 15726048801, 18681913905, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  31713495459, 36341832099, 40926265875, 45458350611, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 41391913044, 43774277716, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 41390598021, 43774277781, 0, 0, 0,
  0, 0, 0, 32306245926, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 35863597671, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774277721, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 0, 2841146913, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841146916
]⟩

private def group3_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887496727, group3_pathWords39, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords39.checked 17905887496727 = true from checked_of_cells (cells := group3_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w4029, some w695, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w32864, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2665, none, none, some w275, some w350,
  none, some w19259, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5259, some w1284, none, some w2550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5019,
  none, some w4386, none, none, none, none, none, none, none, none, none, some w6182,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w12551, some w751, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, some w11128, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24224, none, some w11215, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group3_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581492626465, 662338819105,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 727333613860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681914145, 0, 0, 31768290081, 36345324321,
  0, 45458350881, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32368898340, 36345324324, 0, 45505458468, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 0, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 2023056161,
  2271560241, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 2304127268, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2235700071, 0, 2840863591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group3_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887498775, group3_pathWords40, 2, [0, 3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords40.checked 17905887498775 = true from checked_of_cells (cells := group3_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, some w4575, some w275, some w350,
  some w1299, some w7994, none, none, none, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, some w6462, some w9282, some w123, some w2682, none, none,
  none, none, some w201, some w986, some w1332, some w6137, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w5871,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, none, none, some w14823,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group3_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  41391973697, 45505475121, 0, 0, 0, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  30622976419, 36273674659, 40926265635, 45505475091, 0, 0, 0, 0, 23211909908,
  27256304148, 31769375252, 36866302740, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 0, 0, 2841014804, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group3_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887560207, group3_pathWords41, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group3_pathWords41.checked 17905887560207 = true from checked_of_cells (cells := group3_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w4575, some w275, some w350,
  some w418, some w2153, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, some w2173,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w2679, some w2901, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17905
]
private def group3_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  41397146657, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 45505475346, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 40892838180, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2840863606
]⟩

private def group3_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887625751, group3_pathWords42, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group3_pathWords42.checked 17905887625751 = true from checked_of_cells (cells := group3_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, none, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, some w559, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, some w4864, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, some w2254, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, some w2253, some w4588, none, none,
  none, none, none, none, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w96, some w23, some w13130, some w10314, none, none, none, none, none, none, none, some w27609,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, some w14762, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w25112, none, none, none, none, none, none, none, none,
  none, some w17786
]
private def group3_pathWords43 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 0, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 662249437270, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 31231419169, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 31231419154,
  36311769874, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391781974, 43774146646, 0, 0,
  0, 0, 0, 0, 0, 35863597639, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 2737076310, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2737075800, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737075801
]⟩

private def group3_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905887756823, group3_pathWords43, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group3_pathWords43.checked 17905887756823 = true from checked_of_cells (cells := group3_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w73, some w406, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group3_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group3_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905891688983, group3_pathWords44, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords44.checked 17905891688983 = true from checked_of_cells (cells := group3_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w4575, some w275, some w350,
  some w79, some w2302, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w10026, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group3_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2506588961, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group3_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905895883287, group3_pathWords45, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords45.checked 17905895883287 = true from checked_of_cells (cells := group3_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, some w2617, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7852, some w14, some w4575, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w5521, some w15, some w4574, some w4344, some w360, none, none,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w4608, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w7413, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords46 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19451451953, 23211909921, 27788944161, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451451954, 23211909906, 27788944146, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590038, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774149991, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905904271895, group3_pathWords46, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group3_pathWords46.checked 17905904271895 = true from checked_of_cells (cells := group3_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w31057, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, none, some w31056, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w15598, some w689, none, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, some w1102, some w15715, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w1570, some w349, some w15, some w1689, some w5545, some w360, some w124, some w88,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w1332, some w15158, none, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w29150, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9121, none, none, some w4324, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group3_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517100679745, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517100679490, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517100679700, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637878375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27792851250, 32318792466,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 31769375252, 36064342548, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776317543, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985585938, 0, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group3_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921049119, group3_pathWords47, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords47.checked 17905921049119 = true from checked_of_cells (cells := group3_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w31058, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1025, some w18451, some w350,
  some w80, some w1334, none, none, some w17, some w349, some w15, some w1043, some w18450, some w360, some w85, some w1358,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517100680225, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851745, 31819383585, 36345324321,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 27792851730, 31819383570,
  36345324306, 40926266130, 45506446098, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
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

private def group3_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921049143, group3_pathWords48, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords48.checked 17905921049143 = true from checked_of_cells (cells := group3_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w5006, some w350,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w5545, some w360, none, some w142,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w3272, some w27243, some w6129, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24052, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32318792481, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 32318792466,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27792847140, 31819378980, 36064342308, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988711201,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921049367, group3_pathWords49, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords49.checked 17905921049367 = true from checked_of_cells (cells := group3_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w31039, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, some w3730, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w5545, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w5254, some w6130, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, some w29127, none, none, none, none,
  none, some w671, some w21, some w5013, none, some w6512, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517044804145, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  31819383315, 36341832099, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 43774282068, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36341627541, 0, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921051159, group3_pathWords50, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords50.checked 17905921051159 = true from checked_of_cells (cells := group3_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w489, some w2665, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w5545, some w360, none, some w6521,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w5527, some w22, some w5259, some w6129, none, some w165, none, none, none, none,
  none, some w671, some w21, none, some w160, some w2084, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w348, some w29824,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12551, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11215
]
private def group3_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 15729054753, 18681914145, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32318792466,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36064342308, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45453808488,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023056161,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2840863591
]⟩

private def group3_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921053207, group3_pathWords51, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords51.checked 17905921053207 = true from checked_of_cells (cells := group3_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4187, some w30767, some w5065, some w31292, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w30766,
  some w3430, some w172, some w3568, some w32459, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, none, some w1233, some w5006, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w622, none, none, some w7416, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w6171, none, none, none, none, none, none, none, none,
  none, some w8605, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23550,
  none, some w149, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w515, none, none, some w25594,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17395, none, none, some w2206, none, none, none, none,
  none, none, none, none, none, some w12734
]
private def group3_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361438419505, 448593762865, 490790754865, 577442781745, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 448590489940,
  517100679460, 581525188900, 662249637460, 700389427540, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 0, 27792851505, 32318792481, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31769375012, 0, 0, 43774346836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167615777, 0, 1737073441, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 2023371044, 0, 0, 2841020196, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1913891158, 0, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844152871
]⟩

private def group3_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921114647, group3_pathWords52, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords52.checked 17905921114647 = true from checked_of_cells (cells := group3_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30768, some w4196, some w107, some w4037, some w32599, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, some w32863, none, none, none, none, none, some w4, some w198, none,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, some w32847, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5006, some w350,
  some w418, some w29848, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w3675, some w5050, none, none, none, none, none, none, none, none, some w348, some w29827,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, some w4543, some w24601, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12562, some w8427, some w17904, none, none, none, none, none, none,
  none, none, some w5222, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group3_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 448617075745, 496765391905, 591152960545, 662356513825,
  702068380705, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 727301173540, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260936040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 32318792481, 36345324321,
  41397146657, 45456323361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40908366135, 45506445879, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45453817704,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  2304144161, 2506650401, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253660471, 2556772919, 2840863031,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group3_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905921180183, group3_pathWords53, 2, [0, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords53.checked 17905921180183 = true from checked_of_cells (cells := group3_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w30953, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  some w3430, some w172, some w62, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w489, some w342, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w5545, some w360, none, none,
  none, none, none, some w6094, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, some w3954, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group3_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508991740465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  517100679460, 581525188900, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15729054753, 18631729953, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 1985585953,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group3_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905925243415, group3_pathWords54, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group3_pathWords54.checked 17905925243415 = true from checked_of_cells (cells := group3_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w30954, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, some w2056, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w26944, some w5006, some w350,
  some w2604, some w2302, none, none, some w17, some w349, some w15, some w6457, some w5545, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3532, some w6129, some w3285, some w29847, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14584, none, none, some w25593, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 509015053345, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27978716193, 32318792481, 36345324321,
  41398195233, 45456261921, 0, 0, 15729124674, 18631729938, 23211909906, 27786908994, 32318792466,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769243940, 36064342308, 40105423140, 45456306468, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985577761,
  0, 0, 2841019169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905929437719, group3_pathWords55, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group3_pathWords55.checked 17905929437719 = true from checked_of_cells (cells := group3_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w30956, none, none, some w11, none, none,
  none, some w2355, none, some w2553, some w30955, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w25801, some w489, some w26265, some w14, some w26946, some w3834, some w350,
  some w79, some w41, none, none, some w17, some w26264, some w15, some w26945, some w4344, some w360, none, none,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, none, none, none, none, none,
  none, some w671, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, some w6170, none, none, none, none, none, none, none, some w115,
  some w35, some w6517, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group3_pathWords56 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 509026607905, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 509026607890, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9804552753, 15729054753, 19433890593, 23211909921, 27990270753, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19433890578, 23211909906, 27990270738, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group3_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905937826327, group3_pathWords56, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group3_pathWords56.checked 17905937826327 = true from checked_of_cells (cells := group3_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w689, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, some w350,
  none, some w6518, none, none, some w436, some w51, some w15, some w1689, some w1312, some w360, some w124, some w88,
  none, none, none, some w134, none, some w1583, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, none, some w474, none, none, none, none,
  none, some w400, some w86, none, none, some w588, none, none, none, none, none, none,
  some w479, some w90, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11051, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group3_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581525189140, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 27792851250, 31763544722,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1096186002, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group3_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390811215, group3_pathWords57, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group3_pathWords57.checked 17906390811215 = true from checked_of_cells (cells := group3_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w9447, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32550, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w350,
  none, none, none, none, some w950, some w7850, some w15, some w1689, some w10165, some w360, some w124, some w88,
  none, none, none, some w134, some w2666, some w1583, some w1166, some w27723, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, none, some w4382, none, none, none, none,
  none, some w992, some w86, some w15169, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w4380, none, none, none, none, none, none, none, some w904,
  some w113, some w29265, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14492, none, none,
  none, some w894, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w25139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group3_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581452536370,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700773045880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 13226113170, 18681913650, 23211909906, 27792851250, 31696722482,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 27792851235,
  31763540387, 36340783395, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 0, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340644501, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 43798315367, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1167619602, 0, 0,
  0, 2271559986, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2737395220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group3_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390812175, group3_pathWords58, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group3_pathWords58.checked 17906390812175 = true from checked_of_cells (cells := group3_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w13367, none, some w13463, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w13484, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17965, some w691, some w2665, some w14, none, some w3063, some w350,
  none, some w29338, none, none, some w11254, some w2878, some w15, some w1689, some w12899, some w360, some w124, some w88,
  none, none, none, some w134, some w2882, some w1583, some w2889, none, some w123, some w93, none, none,
  none, none, some w11307, some w82, some w11376, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w15114, some w90, none, some w4380, none, none, none, none, none, none, none, some w15211,
  some w113, some w15460, none, none, none, none, none, none, none, none, some w15272, some w15462,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group3_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581492626450,
  0, 701816722450, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727259952760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9503806785, 13581641025, 18681914145, 23211909921, 0, 32365569345, 36345324321,
  0, 43863545153, 0, 0, 14621955090, 18681914130, 23211909906, 27792851250, 31736812562,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27792851235,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 24032719380,
  27793175060, 32368898580, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32368759350, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36863812455, 41391572327, 45453747047, 0,
  0, 0, 0, 0, 0, 0, 0, 40065185400, 45453751928,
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
  2837526136
]⟩

private def group3_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390815247, group3_pathWords59, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group3_pathWords59.checked 17906390815247 = true from checked_of_cells (cells := group3_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, none, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w12568, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11128, none, some w9175,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group3_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271455521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304127268, 0, 2840998180, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group3_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390815255, group3_pathWords60, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords60.checked 17906390815255 = true from checked_of_cells (cells := group3_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w845, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w350,
  none, none, none, none, some w950, some w14899, some w15, some w1689, some w1312, some w360, some w124, some w88,
  none, none, none, some w134, none, some w1583, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, some w928, some w29267, none, none, none, none,
  none, some w992, some w86, some w958, none, some w5583, none, none, none, none, none, none,
  some w1022, some w90, none, some w9383, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w29266,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17266, none, none,
  none, some w894, none, some w25590, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w9159,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group3_pathWords61 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 13226113170, 17572403762, 23211909906, 27792851250, 31763544722,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 41391584852, 43798325012, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 0, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43790076246, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43798315384,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1167618354, 0, 0,
  0, 2271559986, 0, 2841014578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2737407764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group3_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390843919, group3_pathWords61, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group3_pathWords61.checked 17906390843919 = true from checked_of_cells (cells := group3_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w18311, none, some w360, some w1694, some w13171,
  none, none, none, some w134, some w1741, some w368, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, some w622, some w11434, some w928, some w10352, none, none, none, none,
  none, some w87, some w21, some w5263, none, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w13225,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w5225, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w14759, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14820
]
private def group3_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27669468482, 0,
  36345324306, 41390925122, 43779659074, 0, 0, 0, 18630611475, 22583675299, 27792851475,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36866298660, 41391584852, 45456233252, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453816184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2737067633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2736228694, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863096
]⟩

private def group3_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390843927, group3_pathWords62, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group3_pathWords62.checked 17906390843927 = true from checked_of_cells (cells := group3_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group3_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w950, none, none, some w1689, none, some w360, none, some w88,
  none, none, none, none, none, some w1583, none, some w5018, none, some w5590, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5871,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12450, none, none, some w312,
  none, some w894, none, some w3648, none, none, none, none, none, some w11087, none, some w24401,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group3_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 0, 0, 27792851250, 0,
  36345324306, 0, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  0, 36816966675, 0, 45406901267, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826644594, 0, 0, 1737073426,
  0, 2271559986, 0, 2736019058, 0, 0, 0, 0, 0,
  1704489491, 0, 2304143891, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group3_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390876687, group3_pathWords63, 2, [1, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group3_pathWords63.checked 17906390876687 = true from checked_of_cells (cells := group3_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch18 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w65, none, some w3, none, some w84, none, none, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w15627, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w12747, some w691, some w4771, some w202, some w4573, none, some w4589,
  none, some w19103, none, none, some w11256, some w4770, some w203, some w4997, some w1312, some w4588, some w124, some w88,
  none, none, none, some w134, some w7857, some w1311, some w1166, some w13019, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, none, some w474, none, none, none, none,
  none, some w992, some w86, some w7369, some w1948, some w2217, none, none, none, none, none, none,
  some w1022, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w15382,
  none, none, none, none, none, none, none, none, none, some w11569, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12581, none, some w14824, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group4_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580913441110, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804417, 13581641025, 19165455137, 22675039009, 27721835297, 0, 36311769889,
  0, 43798325057, 0, 0, 15725917202, 19165455122, 22675038994, 27721835282, 31763544722,
  36311769874, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23207160227, 27186991635,
  31763540387, 36866310435, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812441445, 41391572837, 43774478149, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43774465144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789874777, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2304144402, 0, 2841015314, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group4_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906391073295, group4_pathWords0, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords0.checked 17906391073295 = true from checked_of_cells (cells := group4_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, none, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w202, some w4573, some w820, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w203, some w4997, none, some w4588, none, none,
  none, none, none, some w134, none, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, none, some w2082, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w15382,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w12582, none, some w12713, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w25137, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25138
]
private def group4_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22675039009, 27721835297, 31763634737, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22675038994, 27721835282, 0,
  36311769874, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774465144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2304144417, 0, 2841015329, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2737394806, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737394808
]⟩

private def group4_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906391073303, group4_pathWords1, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords1.checked 17906391073303 = true from checked_of_cells (cells := group4_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w9431, some w1111, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w8673,
  none, some w689, some w598, some w32552, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w32551,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9194, some w691, some w291, some w14, none, none, some w350,
  none, some w29268, none, none, some w7306, some w51, some w15, some w1689, some w15091, some w360, some w124, some w88,
  none, none, none, some w134, some w3058, some w1583, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w7975, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w12715,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25136
]
private def group4_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444550453810, 508217039410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444548229460,
  0, 581525189140, 662265427540, 700773201940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700773046390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572804481, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321,
  0, 43798325121, 0, 0, 15725918226, 18630613554, 23211909906, 27792851250, 32233593394,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27792851235,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43790136921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2841016340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737394712
]⟩

private def group4_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906392908303, group4_pathWords2, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords2.checked 17906392908303 = true from checked_of_cells (cells := group4_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w291, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w134, none, some w368, some w248, some w324, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14753
]
private def group4_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630611505, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  31763630499, 36344965539, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735901014
]⟩

private def group4_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906395005463, group4_pathWords3, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords3.checked 17906395005463 = true from checked_of_cells (cells := group4_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w7450, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11774,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w18336, none, some w350,
  some w2893, some w2302, none, none, some w950, some w51, some w15, some w1689, some w9263, some w360, some w124, some w2397,
  none, none, none, some w134, none, some w1583, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w8510, some w5827, some w8567, some w10353, none, none, none, none,
  none, some w992, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w13075, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group4_pathWords4 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27786384705, 0, 36345324321,
  39250781505, 45456261921, 0, 0, 13226113170, 18630613554, 23211909906, 27792851250, 32273683474,
  36345324306, 40926265650, 45456261906, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769244180, 36345291540, 40105423380, 45456261908, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40065185910, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group4_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906399199759, group4_pathWords4, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords4.checked 17906399199759 = true from checked_of_cells (cells := group4_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2356, none, some w2554, some w132, none, none, some w464, none, none,
  some w26, some w2355, some w4399, some w2553, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, some w9496,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w7014, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w18144, some w14, some w245, some w3834, some w350,
  none, none, none, none, some w18028, some w5521, some w15, some w258, some w4344, some w360, some w124, some w88,
  none, none, none, some w18143, none, some w15031, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w5827, none, some w474, none, none, none, none,
  none, some w992, some w86, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w3412, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w15384, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w25047
]
private def group4_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 311223231250, 371384728210, 444602098450, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391442550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638066265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 19451449905, 23211909921, 27188110113, 32285238049, 36345324321,
  0, 0, 0, 0, 13229319570, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 19451449875, 0, 27787629075,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776505433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735904072
]⟩

private def group4_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906407588367, group4_pathWords5, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords5.checked 17906407588367 = true from checked_of_cells (cells := group4_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w6195, none, some w453, none, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w10400,
  some w699, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w5097,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w4575, some w275, some w350,
  none, none, none, none, some w950, some w51, some w15, some w4574, some w289, some w360, some w124, some w88,
  none, none, none, some w134, none, some w1583, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w1332, some w5827, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w8565, some w2081, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, none,
  none, some w894, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24236, none, some w11184,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8447
]
private def group4_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444617276050, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444623106580,
  508292641300, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726438008950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27788944161, 31768290081, 36345324321,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31769375252, 36345291540, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243241590, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 2271559986, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2241475092, 0, 2735904852, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648472
]⟩

private def group4_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906424365583, group4_pathWords6, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords6.checked 17906424365583 = true from checked_of_cells (cells := group4_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w4574, some w289, some w360, none, none,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w11184,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12648
]
private def group4_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2735904852, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904854
]⟩

private def group4_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906424365591, group4_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group4_pathWords7.checked 17906424365591 = true from checked_of_cells (cells := group4_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1233, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w5545, some w360, none, none,
  none, none, none, some w134, none, some w368, some w5254, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, some w474, none, none, none, none,
  none, some w671, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group4_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851505, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318792466,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  31819383315, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 43798525524, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group4_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906457920023, group4_pathWords8, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords8.checked 17906457920023 = true from checked_of_cells (cells := group4_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w689, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, some w350,
  none, some w5863, none, none, some w613, some w121, some w15, some w1689, some w1270, some w360, some w124, some w88,
  none, none, none, some w4984, none, some w1583, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w1332, some w6478, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, none, none, some w7820, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group4_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581525189140, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 36345324321,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 32373937234,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 27792851235,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 0, 0, 2744677970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group4_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682191, group4_pathWords9, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords9.checked 17906927682191 = true from checked_of_cells (cells := group4_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w3565, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w3387, some w319, some w368, none, some w6130, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w6961, none, none, none, none,
  none, some w191, some w21, some w5013, none, some w2989, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w29379,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, some w5492, none, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group4_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581469313585, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  0, 36341832099, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43795319124, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36341627541, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43911489144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  2271580961, 0, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group4_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927684119, group4_pathWords10, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords10.checked 17906927684119 = true from checked_of_cells (cells := group4_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, some w11330, none, some w350,
  some w1299, some w4828, none, none, some w613, some w121, some w15, some w1689, none, some w360, some w124, some w88,
  none, none, none, some w7307, some w767, some w1583, none, some w9282, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, some w343, some w29381, none, none, none, none,
  none, some w773, some w86, some w284, none, some w5585, none, none, none, none, none, none,
  some w832, some w90, some w774, some w943, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w29377,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12450, none, none, some w312,
  none, none, none, some w3648, none, none, none, none, none, some w11087, none, none,
  none, some w9176, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group4_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 27686245697, 0, 36345324321,
  41391973697, 45418505537, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 0,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 22567946659, 27792851235,
  0, 36273674659, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 41390601812, 43911639572, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946650981, 0, 43914830149, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43911484024,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826644594, 0, 0, 1737073426,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  1704489491, 0, 0, 0, 2841014803, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group4_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927747599, group4_pathWords11, 3, [1, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords11.checked 17906927747599 = true from checked_of_cells (cells := group4_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4193, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w1973, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w6094, none, some w368, some w248, none, some w16, some w5049, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w1345, some w29383, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, none, some w29380, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group4_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444567231025, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763630385, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 17858714019, 0, 27792851475,
  31763630499, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 39479440980, 43911641124, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43911489654, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group4_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906931876375, group4_pathWords12, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords12.checked 17906931876375 = true from checked_of_cells (cells := group4_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, none, some w117, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, some w25803, some w150, some w26272, some w14, some w26857, some w1108, some w350,
  some w79, some w41, none, none, some w17, some w26271, some w15, some w26856, some w1157, some w360, none, some w456,
  none, none, none, none, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w6170, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9985, some w24102, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541
]
private def group4_pathWords13 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650225, 15442793505, 19451450145, 23211909921, 27787629345, 31764026145, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 19451450130, 23211909906, 27787629330, 31764026130,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699255073, 2017825569,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014
]⟩

private def group4_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906944459287, group4_pathWords13, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords13.checked 17906944459287 = true from checked_of_cells (cells := group4_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1233, some w320, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1689, some w328, some w360, some w124, some w88,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w3988, none, none, none, none, none, none,
  none, some w239, some w86, none, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17517, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792851505, 31764095777, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851250, 31764095762,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271581202, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001423903, group4_pathWords14, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group4_pathWords14.checked 17908001423903 = true from checked_of_cells (cells := group4_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w1233, some w320, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w360, none, none,
  none, none, none, some w3651, some w280, some w368, none, some w3403, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, some w7421, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, none, none, some w11122, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group4_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792851505, 31764095777, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36345324306, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 0, 0,
  2271581217, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309165652, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group4_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001424023, group4_pathWords15, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group4_pathWords15.checked 17908001424023 = true from checked_of_cells (cells := group4_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w70, none, some w2776, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w320, some w350,
  some w79, some w141, none, none, some w17, some w2879, some w15, some w3271, some w328, some w360, none, some w142,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w622, some w1284, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w23, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9975,
  none, none, none, some w2067, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10070,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 31764095777, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 31764095762,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 31769375012, 36345324324, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610033, 0, 0, 0,
  2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2740353172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001424151, group4_pathWords16, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group4_pathWords16.checked 17908001424151 = true from checked_of_cells (cells := group4_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, some w931,
  none, some w1458, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w1278, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5520, some w14, none, none, some w350,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, some w1284, none, some w6961, none, none, none, none,
  none, none, none, some w6929, none, some w7976, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  some w3645, none, none, some w11122, none, some w7295, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17309, none, none, some w7797, none, some w25038,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group4_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 581466040645, 0, 700388444485, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681913905, 23211909921, 0, 0, 36345324321,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36345324324, 0, 43795319124, 0, 0, 0, 0,
  0, 0, 0, 36341786949, 0, 43795319109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 1450742817, 0, 0,
  2271581217, 0, 2839896625, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1445018260, 0, 0, 2309170772, 0, 2735891860, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group4_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001425943, group4_pathWords17, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords17.checked 17908001425943 = true from checked_of_cells (cells := group4_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w4435, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w1597, some w1233, some w1444, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w1616, none, some w1465, some w360, none, some w6521,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w1284, none, some w165, none, none, none, none,
  none, some w87, some w21, some w27738, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w918, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6428
]
private def group4_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 22708445985, 27792851505, 32367797025, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 22708445970, 0, 32367797010,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36345324324, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342670485, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839688824
]⟩

private def group4_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001427991, group4_pathWords18, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords18.checked 17908001427991 = true from checked_of_cells (cells := group4_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, none, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w4994, some w320, some w350,
  some w1299, some w7988, none, none, none, some w51, some w15, some w1689, some w328, some w360, some w124, some w88,
  none, none, none, some w7307, some w3146, some w3656, none, some w3538, some w123, some w3688, none, none,
  none, none, some w201, some w82, some w1332, some w6137, some w343, some w6183, none, none, none, none,
  none, some w239, some w86, some w3987, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w337, some w5871,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w25095, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group4_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080625, 31764095777, 36345324321,
  41391973697, 45438366257, 0, 0, 0, 18630613554, 23211909906, 27792851250, 31764095762,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 17489615267, 23211884835, 27189080595,
  0, 36848431635, 40926265635, 45438366227, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36866302740, 41390601812, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36273629509, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2736867670, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group4_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001489423, group4_pathWords19, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords19.checked 17908001489423 = true from checked_of_cells (cells := group4_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w14904, some w14, some w1233, some w320, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w360, none, none,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w3688, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w7417, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w11122, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 17840839217, 23211909921, 27792851505, 31764095777, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36345324306, 0, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2271581217, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001489431, group4_pathWords20, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords20.checked 17908001489431 = true from checked_of_cells (cells := group4_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group4_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group4_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001554967, group4_pathWords21, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords21.checked 17908001554967 = true from checked_of_cells (cells := group4_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w70, none, some w11, none, none,
  none, some w2, none, some w83, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w2745, some w4573, some w320, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w2744, some w4997, some w328, some w4588, none, none,
  none, none, none, none, some w280, some w368, none, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w7420, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14549, none, some w631, none, some w4758, none, none,
  none, none, none, none, none, some w1140, none, some w11177, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 23207715617, 27721835297, 31764095777, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 23207715602, 27721835282, 31764095762,
  36311769874, 0, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1732393621, 0, 2309165637, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735884630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001686039, group4_pathWords22, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords22.checked 17908001686039 = true from checked_of_cells (cells := group4_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w4193, some w143, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  none, some w172, some w62, some w32466, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w26293, some w14, some w1233, some w320, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w360, none, none,
  none, none, none, some w26292, some w280, some w368, some w2289, some w3403, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w4009, none, none, none, none, none, none, none, some w115,
  some w35, some w8607, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, some w11122, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14617, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords23 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444567231025, 508218087985, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  0, 581525188900, 662249698900, 700390532500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 19686457905, 23211909921, 27792851505, 31764095777, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36345324306, 0, 0, 0, 0, 0, 19686457875, 23211885075, 27792851475,
  31764087315, 36345299475, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43797529959, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  2271581217, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2184877415, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908005618199, group4_pathWords23, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords23.checked 17908005618199 = true from checked_of_cells (cells := group4_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w2223, none, some w70, some w38, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25810, some w26012, some w14943, some w14, some w5534, some w1995, some w350,
  some w1980, some w2302, none, none, some w17, some w14942, some w15, some w6457, some w2119, some w360, some w1997, some w2397,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w7428, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17498, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group4_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444590543905, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9820338225, 15156483105, 19686458145, 23211909921, 27786908705, 31764087585, 36345324321,
  39819117345, 45456261921, 0, 0, 15729124674, 19686458130, 23211909906, 27786908994, 31764087570,
  36345324306, 39819117330, 45456261906, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45435029349, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2208912417, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group4_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908009812503, group4_pathWords24, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords24.checked 17908009812503 = true from checked_of_cells (cells := group4_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1233, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, none, some w280, some w368, some w5254, some w3403, some w16, some w392, none, none,
  none, none, some w510, some w22, some w622, some w6129, none, none, none, none, none, none,
  none, some w671, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w348, some w29111,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3954, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group4_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792851505, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 27792851475,
  31819383315, 36345299475, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31769375012, 36064342308, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774154088,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985585953,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group4_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908068532759, group4_pathWords25, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords25.checked 17908068532759 = true from checked_of_cells (cells := group4_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, none, some w5338, none, some w11, none, none,
  some w26, some w2, some w285, some w600, none, some w6205, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  none, some w1039, none, some w580, none, none, none, none, none, some w2997, none, some w31436,
  none, none, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, some w32476, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, none, none, none, none,
  none, some w41, none, none, some w17, some w51, none, none, none, none, none, some w88,
  none, none, none, some w522, none, none, none, none, none, some w176, none, none,
  none, none, none, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, some w4531, some w955,
  none, none, none, none, none, some w1119, none, none, some w3805, some w2109, none, none,
  none, none, none, some w3649, none, none, none, some w23478, none, none, none, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, some w7827
]
private def group4_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 0, 581592884545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 0, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 581592880165, 0, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 700417665415, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 0, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124674, 18630613554, 0, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 982930465, 1164550945, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 982930450, 1164550930, 0, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 1092970915, 0,
  0, 0, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841977620
]⟩

private def group4_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907679, group4_pathWords26, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords26.checked 17910148907679 = true from checked_of_cells (cells := group4_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, some w13372, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, some w6205, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w1039, none, some w580, none, none, none, none, none, some w2307, none, some w31438,
  none, none, none, none, none, none, none, none, some w2456, none, none, none,
  none, none, none, none, none, none, none, some w2458, none, some w32564, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w902, none,
  some w80, some w1037, none, none, none, some w51, some w15, some w1845, some w917, some w15187, some w85, some w88,
  none, none, none, none, none, none, some w1817, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8516, some w1272, some w1116, some w920, none, none, none, none,
  none, some w146, some w27263, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w7928, none, none, none, none, none, none, none, none, none, some w200,
  some w8587, some w3855, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w23349, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7827
]
private def group4_pathWords27 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 581592892705, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 581592880210,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 581592891685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 701172640135, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32369885985, 0,
  40926266145, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32369885970,
  36349555730, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885475, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32369877780, 36349555220, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837077797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627680065, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841977620
]⟩

private def group4_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907695, group4_pathWords27, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords27.checked 17910148907695 = true from checked_of_cells (cells := group4_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w13372, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w1113, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w917, some w15188, some w85, some w204,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w15117, some w503, some w1554, some w2175, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group4_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581592892705, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32369885970,
  36349555794, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369877300, 36349554980, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group4_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907703, group4_pathWords28, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords28.checked 17910148907703 = true from checked_of_cells (cells := group4_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w10426, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  none, some w31437, none, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1297, some w27799,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w10179, some w27798, none, some w1132,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w7419, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, some w955,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23493, none, none, none, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, some w8454
]
private def group4_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581592884305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  0, 581592880420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32369885745, 36349555281,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 31837066562,
  36349555026, 0, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 1164550945, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108699555, 0,
  0, 0, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841973540
]⟩

private def group4_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907735, group4_pathWords29, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group4_pathWords29.checked 17910148907735 = true from checked_of_cells (cells := group4_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w990, none, some w11, none, none,
  some w26, some w2, some w285, some w477, none, some w7467, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w4343, some w11418,
  some w79, some w141, none, none, some w17, some w51, some w15, some w1035, some w12920, some w10220, some w124, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w7891, some w1272, some w684, some w1276, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14828
]
private def group4_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 31837082657, 36349555265,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31837082642,
  36349555010, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369881620, 36349555220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981460
]⟩

private def group4_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907807, group4_pathWords30, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group4_pathWords30.checked 17910148907807 = true from checked_of_cells (cells := group4_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w5898, none, some w5382, none, none, none, none, none, some w31, none, some w846,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w436, some w51, some w15, none, none, none, none, some w88,
  none, none, none, some w1173, some w2073, none, none, none, none, some w93, none, none,
  none, none, some w201, none, none, none, none, some w1451, none, none, none, none,
  none, none, none, none, none, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, some w2109, some w829, none,
  none, none, none, some w1641, none, none, none, some w23517, some w17291, none, none, none,
  none, some w2115, none, none, none, none, some w7256, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group4_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 581592883540, 0, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 1158834595, 1410492835,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1452945940, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group4_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148909647, group4_pathWords31, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords31.checked 17910148909647 = true from checked_of_cells (cells := group4_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, some w5338, none, none, none, none,
  some w26, some w2, some w698, some w600, some w793, some w6205, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, some w1039, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, some w32481, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w139, none, none, some w10180, some w1067,
  none, none, none, none, none, some w51, none, none, some w1846, some w1273, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8516, some w1272, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w200,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w955,
  none, none, some w24136, some w1296, none, none, none, none, none, some w2109, none, none,
  some w6055, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5488, some w3379, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group4_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 581592884545, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 700420614535, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18630613553, 0, 0, 31837070657, 36946732353,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 32369885490,
  36946658658, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32369877780, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164550945, 0, 0, 2023117361,
  2271847201, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  2023117842, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852, 2271552276, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group4_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148909711, group4_pathWords32, 2, [0, 1, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords32.checked 17910148909711 = true from checked_of_cells (cells := group4_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w7467, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, some w32577, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2751, some w27801,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w12920, some w1273, some w124, some w142,
  none, none, none, some w1173, none, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w7891, some w1272, some w684, some w1451, none, none, none, none,
  none, some w239, some w1402, some w2978, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, none, none, none, none, none, none, none, none, none, some w268,
  some w4817, some w3548, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5488
]
private def group4_pathWords33 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 701490162055, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36349556033,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 31837082642,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369881620, 36349555220, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816852
]⟩

private def group4_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148909839, group4_pathWords33, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords33.checked 17910148909839 = true from checked_of_cells (cells := group4_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, some w68,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w1297, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2741, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3985, some w503, none, some w1506, none, none, none, none,
  none, some w87, some w532, some w1188, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17466, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group4_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 581592879685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32369885745, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36349554980, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40925999685, 45507547717, 0, 0, 0,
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
  0, 0, 0, 2023100997, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group4_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148910615, group4_pathWords34, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords34.checked 17910148910615 = true from checked_of_cells (cells := group4_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w1297, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1846, some w607, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w546, none, none, none, none,
  none, some w239, some w7354, some w2978, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14826
]
private def group4_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32369885745, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36349555013, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2841846085
]⟩

private def group4_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148911647, group4_pathWords35, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group4_pathWords35.checked 17910148911647 = true from checked_of_cells (cells := group4_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w6205, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, some w1039, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, none,
  some w6150, some w1037, none, none, none, some w51, some w15, none, some w1846, some w607, some w124, some w88,
  none, none, none, none, none, none, some w1817, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8516, some w1272, some w1116, some w546, none, none, none, none,
  none, some w146, some w7354, some w1819, some w564, some w897, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w3855, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  some w6055, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24133, none, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group4_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 0,
  40926127425, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885475, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32369877780, 36349555220, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32369746245, 36349554981, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  2023117842, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023109140, 0, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group4_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148911759, group4_pathWords36, 3, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords36.checked 17910148911759 = true from checked_of_cells (cells := group4_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w422, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1067,
  none, none, none, none, none, some w51, some w15, none, some w1846, some w607, some w124, some w88,
  none, none, none, some w1173, none, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w1272, none, some w546, none, none, none, none,
  none, some w239, some w7354, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14602, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group4_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36946732353,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36349555220, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023104837, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group4_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148913679, group4_pathWords37, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords37.checked 17910148913679 = true from checked_of_cells (cells := group4_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, none, some w11, none, none,
  some w26, some w2, some w136, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1249, some w1297, some w11418,
  some w79, some w41, none, none, some w1478, some w359, some w15, some w1035, some w1846, some w10220, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w19087, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, some w4531, none,
  none, none, none, none, none, some w1843, none, none, some w3805, none, none, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, some w4321
]
private def group4_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175105, 32369885745, 36349555265,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 32369885490,
  36349555010, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789871495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 982930465, 0, 0, 0, 0,
  0, 0, 2844222497, 0, 0, 982930450, 0, 0, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2841985555
]⟩

private def group4_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148915743, group4_pathWords38, 3, [0, 1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group4_pathWords38.checked 17910148915743 = true from checked_of_cells (cells := group4_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, some w5338, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, some w6205, none, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, some w1039, none, some w580, none, none, none, none, none, some w31, some w833, some w846,
  none, some w7027, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w13443, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w340, some w14, none, none, none,
  none, none, none, none, none, some w359, some w15, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23344, none, some w955,
  some w3509, none, none, none, none, none, none, none, none, some w2109, some w7772, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7256
]
private def group4_pathWords39 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 581592884545, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581592883525, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 700387191175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 625383985, 0, 1164550945, 1416209185, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1416209170, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940
]⟩

private def group4_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148915855, group4_pathWords39, 2, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords39.checked 17910148915855 = true from checked_of_cells (cells := group4_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w1039, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, none, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w13443, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w522, some w5241, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w5543, some w503, none, none, none, none, none, none,
  none, some w146, some w532, some w1819, none, none, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w4618, none, none, none, none, none, none, none, none, some w509, some w3292,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, some w4972, none, none,
  none, none, none, none, none, none, some w11106, some w8415, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group4_pathWords40 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 581592879700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 700387191175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 22085601699, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816613, 2271847205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group4_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148915863, group4_pathWords40, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group4_pathWords40.checked 17910148915863 = true from checked_of_cells (cells := group4_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w990, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, some w68,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, some w340, some w14, none, none, none,
  none, some w141, none, none, none, some w359, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, none, some w365, none, none, none, none,
  none, none, none, none, none, some w4388, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  some w3509, none, none, none, none, some w25606, none, none, none, some w2109, some w7772, none,
  none, none, none, some w25605, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, some w25602
]
private def group4_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 581592896545, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 18916942625, 23211909921, 0, 0, 0,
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
  0, 0, 0, 609655345, 0, 1164550945, 1416209185, 0, 0,
  0, 0, 2841924385, 0, 0, 0, 1164550930, 1416209170, 0,
  0, 0, 0, 2841924370, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2841911605
]⟩

private def group4_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148915991, group4_pathWords41, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords41.checked 17910148915991 = true from checked_of_cells (cells := group4_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, none, none, none,
  some w26, some w2, some w136, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, some w846,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, some w8520, some w1067,
  none, none, none, none, some w1478, some w359, some w15, none, some w1846, some w1273, some w124, some w88,
  none, none, none, some w1173, none, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w1272, none, some w1451, none, none, none, none,
  none, some w239, some w1402, some w2978, some w1288, some w1359, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, some w19087, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14602, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group4_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 32373941825, 36946732353,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32369885490,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36349555220, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 43789871495, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023104837, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group4_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148917775, group4_pathWords42, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords42.checked 17910148917775 = true from checked_of_cells (cells := group4_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w2911, none, some w11, none, none,
  some w26, some w2, some w285, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w0, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, some w32479, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, some w15, none, none, some w10220, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8479, none, none, some w1272, none, some w4619, none, none, none, none,
  none, none, none, some w6482, none, some w6529, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, some w829, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7256, none, none, some w11129, none, some w9178,
  none, none, none, none, none, none, none, some w1686, none, some w12716, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group4_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700417804645, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36349555010, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23245300500,
  0, 0, 36349555220, 0, 43796436564, 0, 0, 0, 0,
  0, 0, 0, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1450744370, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 0, 2305237780, 0, 2842108692, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2842108229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group4_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973087, group4_pathWords43, 2, [1, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords43.checked 17910148973087 = true from checked_of_cells (cells := group4_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, none, some w549, none, some w12, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, some w32567, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w11775, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, some w15, none, none, some w15187, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8479, none, none, some w1272, none, some w4619, none, none, none, none,
  none, none, none, some w6482, none, some w6529, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, some w17328, none,
  none, some w1021, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7256, none, none, some w11129, none, some w9178,
  none, none, none, none, none, none, none, some w1686, none, some w12716, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 0, 591146538610,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 701172779365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548367480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36349555730, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23245300500,
  0, 0, 36349555220, 0, 43796436564, 0, 0, 0, 0,
  0, 0, 0, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1452946450, 0,
  0, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945940, 0, 0, 2305237780, 0, 2842108692, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2842108229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973103, group4_pathWords44, 2, [1, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords44.checked 17910148973103 = true from checked_of_cells (cells := group4_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w11775, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12762, some w12764, some w4137, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w917, some w1199, some w85, some w204,
  none, none, none, some w2743, none, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w13236, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w13020,
  some w35, some w13232, none, none, none, none, none, none, none, none, some w13079, some w13233,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group4_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548367480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613052465, 14049445665, 18632700465, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32369885970,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 45473731397, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36881838375, 41390589287, 45471772967, 0,
  0, 0, 0, 0, 0, 0, 0, 40353600120, 45471773304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group4_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973111, group4_pathWords45, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords45.checked 17910148973111 = true from checked_of_cells (cells := group4_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, some w344,
  none, some w3311, none, some w32544, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w4137, none, none, none, some w4359,
  none, some w29251, none, none, none, some w51, none, none, none, some w3842, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1272, none, some w29871, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11036, none, some w955,
  none, none, none, some w1296, none, some w9158, none, none, none, some w2109, none, none,
  none, some w2243, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11129, none, some w9178,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25608
]
private def group4_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147787540, 0, 700742984980, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18632700465, 0, 0, 0, 36946736721,
  0, 43796436561, 0, 0, 0, 18630613554, 0, 0, 0,
  36946663026, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349555220, 0, 45473739092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663315777, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2737268033, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305237780, 0, 2842108692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841973368
]⟩

private def group4_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973135, group4_pathWords46, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords46.checked 17910148973135 = true from checked_of_cells (cells := group4_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, some w6223, none, none,
  some w26, some w2, none, some w600, none, some w6205, none, some w50, none, none, none, some w476,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w31318, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w1272, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17394, none, some w3379, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, none, some w12649, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12650
]
private def group4_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 580448264980, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36349555220, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1770464020, 0, 2271552276, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2736018038, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736018040
]⟩

private def group4_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973199, group4_pathWords47, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords47.checked 17910148973199 = true from checked_of_cells (cells := group4_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w477, none, some w7467, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w3877, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25845, some w130, some w14910, some w14, some w1688, some w11342, some w1575,
  some w1299, some w141, none, none, some w9199, some w51, some w15, none, some w12920, none, some w124, some w142,
  none, none, none, some w2743, some w11289, some w26982, some w1817, some w27993, some w123, some w93, none, none,
  none, none, some w26351, some w82, some w7891, some w1272, some w684, some w1276, none, none, none, none,
  none, some w8502, some w1402, some w6482, none, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w3851, some w13229,
  none, none, none, none, none, none, none, none, none, some w29305, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group4_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591150715510, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10579752257, 15729124673, 18583480097, 23211909921, 27173422881, 30663075137, 36946929441,
  41391973697, 45507564321, 0, 0, 13226121330, 18630613554, 23211909906, 0, 31837082642,
  0, 40926265650, 45507564306, 0, 0, 0, 18632700435, 22567938467, 28327416915,
  32369885475, 36883797075, 40926265635, 45507564563, 0, 0, 0, 0, 22457774612,
  27793175060, 32369881620, 36349555220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 45471699576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843135337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group4_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973327, group4_pathWords48, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group4_pathWords48.checked 17910148973327 = true from checked_of_cells (cells := group4_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, some w730, some w636, none, some w549, none, some w50, none, none, none, some w1952,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w31, none, some w846,
  none, some w32543, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w4137, some w14, none, some w11342, none,
  some w1299, none, none, none, some w9199, some w1540, some w15, none, some w1846, none, some w124, some w88,
  none, none, none, some w2743, some w26364, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w8479, some w82, some w2291, some w1272, some w3544, some w29249, none, none, none, none,
  none, some w8502, some w1402, some w6482, some w5851, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10227,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w9336, some w5593,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9178
]
private def group4_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700742984005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632700465, 23211909921, 0, 30663075137, 0,
  41391973697, 0, 0, 0, 13226121330, 17556871730, 23211909906, 0, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 18632700435, 22572271395, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23245300500,
  27793175060, 32373937748, 36349555220, 40921929300, 43796436500, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 41391972677, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2842108692
]⟩

private def group4_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148974095, group4_pathWords49, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords49.checked 17910148974095 = true from checked_of_cells (cells := group4_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w2911, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, none, some w68,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, some w157, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4137, some w14, none, some w1297, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2743, some w26376, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w503, some w3544, some w1506, none, none, none, none,
  none, some w87, some w532, some w1188, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w5568, some w1747, none, none, none, none, none, none, none, none, some w140, some w5288,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w4972, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group4_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700465, 23211909921, 0, 32369885745, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18632700435, 22590035475, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36349554980, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390855207, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group4_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148974103, group4_pathWords50, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group4_pathWords50.checked 17910148974103 = true from checked_of_cells (cells := group4_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, none, some w636, some w422, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w2094, none, some w1017, none, none,
  none, none, none, none, none, none, some w2268, some w5101, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w4137, some w14, none, some w1503, none,
  some w5028, none, none, none, some w9199, some w51, some w15, none, some w1846, some w607, some w124, some w88,
  none, none, none, some w2743, some w26356, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w8479, some w82, some w4580, some w1272, some w1403, some w546, none, none, none, none,
  none, some w8502, some w7354, some w6482, some w564, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10227,
  some w4373, some w8623, none, none, none, none, none, none, none, none, some w9336, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, some w2243, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24413, none, some w12673, none, none, none, none, none, none,
  none, none, none, some w17911
]
private def group4_pathWords51 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517983327250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632700465, 23211909921, 0, 32373957953, 0,
  40921949505, 0, 0, 0, 13226121330, 18630613554, 23211909906, 0, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18632700435, 22567946595, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23245300500,
  27793175060, 30622258772, 36349555220, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 28327424325, 32369746245, 36883804485, 40926126405, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 41396027687, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 2271847186, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114407, 0, 2741322023,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841842296
]⟩

private def group4_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148977167, group4_pathWords51, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group4_pathWords51.checked 17910148977167 = true from checked_of_cells (cells := group4_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, some w136, some w636, none, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, some w833, some w846,
  none, some w19857, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, none, some w10235, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6482, none, some w6529, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7772, none,
  none, some w2243, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w12716, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25601
]
private def group4_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 581592883525, 0, 700389561925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 0,
  36946658930, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1416209170, 0,
  0, 2271847186, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2842108229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841907832
]⟩

private def group4_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148981263, group4_pathWords52, 2, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords52.checked 17910148981263 = true from checked_of_cells (cells := group4_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, some w211, some w68,
  none, some w19857, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w1297, some w27657,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w26393, some w277, some w297, some w5824, some w16, some w445, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, some w2545, some w29250, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group4_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700389561925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32369885745, 36276967985,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22659232275, 27181681059,
  32369885715, 36276890019, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390601797, 43796436549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group4_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148981271, group4_pathWords53, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords53.checked 17910148981271 = true from checked_of_cells (cells := group4_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w15714, none, none, none, none,
  none, some w859, none, some w15620, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w13453, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w2263, none, some w789,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w15759, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26087, some w4137, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w17, some w12787, some w15, none, some w18402, none, some w1694, none,
  none, none, none, some w2743, some w18171, some w277, some w297, some w27984, some w16, some w29857, none, none,
  none, none, some w18213, some w22, some w4580, some w503, some w928, some w29172, none, none, none, none,
  none, some w18378, some w532, some w18697, none, some w19268, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w18694,
  some w35, some w19265, none, none, none, none, none, none, none, none, some w18833, some w19264,
  none, none, none, none, none, none, none, none, none, some w29167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w11187, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group4_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700474549570, 0, 0, 0, 0, 0, 434900535715, 0,
  580127123875, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700641220180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548309880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15726887537, 18632700465, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18632700210, 23211909906, 0, 30394639682,
  0, 41390925122, 0, 0, 0, 0, 18632700435, 22583667107, 27181681059,
  32369885715, 36881835795, 40926265875, 45471770387, 0, 0, 0, 0, 23245296420,
  27793174820, 30622258772, 36349554980, 41391584852, 43779659348, 0, 0, 0, 0,
  0, 28327359045, 31837065797, 36883739205, 0, 45473673797, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36881834775, 41390589287, 45471769367, 0,
  0, 0, 0, 0, 0, 0, 0, 40353542520, 45471768952,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779245417, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2736202838, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group4_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149005847, group4_pathWords54, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group4_pathWords54.checked 17910149005847 = true from checked_of_cells (cells := group4_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w107, none, some w1802, none, none,
  some w26, some w2, some w285, none, none, some w473, none, some w10467, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w1533, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w1249, some w5001, some w11418,
  some w418, some w41, none, none, some w12768, some w2246, some w15, some w1035, some w15066, some w10220, some w1091, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w14978, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w18380, some w1402, some w18699, none, some w15468, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w2981,
  some w113, some w2992, none, none, none, none, none, none, none, none, some w3542, some w15466,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, some w1418
]
private def group4_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 591152960530,
  0, 702102787090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27793175105, 31047701537, 36349555265,
  41397146657, 45507564577, 0, 0, 14908019730, 18632700690, 23211909906, 27793174850, 31047701522,
  36349555010, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23245304340,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 28327485765, 31837069637, 36883865925, 0, 45473800517, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41391572327, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471765368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2742440978
]⟩

private def group4_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149038623, group4_pathWords55, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group4_pathWords55.checked 17910149038623 = true from checked_of_cells (cells := group4_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, none, none, none,
  some w26, some w2, none, some w600, none, some w473, none, some w10467, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w2459, none, some w32606, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13486, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2208, some w14, some w26987, some w10180, some w1586,
  none, some w29355, none, none, some w12768, some w2246, some w15, some w26984, some w15066, some w27994, some w1091, some w88,
  none, none, none, some w26105, none, none, some w1817, none, some w123, some w176, none, none,
  none, none, some w14978, some w82, some w27084, some w1272, some w5035, some w920, none, none, none, none,
  none, some w146, some w1402, some w1819, none, some w15468, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w18693,
  some w113, some w19263, none, none, none, none, none, none, none, none, some w18832, some w13228,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w2243, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17560, none, some w14830,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14827
]
private def group4_pathWords56 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591152960530,
  0, 702102787090, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591152960020, 0, 702102786580, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548240760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18632700705, 23211909921, 28327486785, 31837070657, 36947060001,
  0, 43881424161, 0, 0, 14908019730, 18632700690, 23211909906, 28327482450, 31047701522,
  36883862610, 41397146642, 45507564562, 0, 0, 0, 17487534195, 0, 0,
  32369885475, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23245304340,
  27793175060, 31047701012, 36349555220, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837069637, 36349554981, 0, 45473800517, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36881830455, 41391572327, 45471765047, 0,
  0, 0, 0, 0, 0, 0, 0, 40353473400, 45471634296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305241620, 0, 2842112532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841977720
]⟩

private def group4_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149038735, group4_pathWords56, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group4_pathWords56.checked 17910149038735 = true from checked_of_cells (cells := group4_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, none, some w10467, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w705, none, none, none, none, none, some w31, none, some w846,
  none, some w32604, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13486, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14859, some w130, some w2208, some w14, none, none, some w1067,
  some w6146, some w19122, none, none, some w12768, some w2246, some w15, none, some w15066, some w1273, some w1091, some w88,
  none, none, none, some w1173, some w26353, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w14978, some w82, some w582, some w1272, some w1239, some w29353, none, none, none, none,
  none, some w18380, some w1402, some w18699, some w5852, some w15468, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w18693,
  some w113, some w19263, none, none, none, none, none, none, none, none, some w18832, some w15466,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24604, some w11217, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group4_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  0, 702102787090, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 702102774085, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548240760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9521685825, 15729124673, 18632700705, 23211909921, 0, 0, 36946732353,
  40922932545, 43881424193, 0, 0, 14908019730, 18632700690, 23211909906, 0, 31047701522,
  36946658658, 41397146642, 45507564562, 0, 0, 0, 17488644515, 22567884915, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23245304340,
  27793175060, 32373941844, 36349555220, 40922850900, 43881423380, 0, 0, 0, 0,
  0, 28327485765, 31837069637, 36883865925, 41397133637, 45473800517, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36881830455, 41391572327, 45471765047, 0,
  0, 0, 0, 0, 0, 0, 0, 40353473400, 45471765368,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2522092408,
  2841777016, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group4_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149040655, group4_pathWords57, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group4_pathWords57.checked 17910149040655 = true from checked_of_cells (cells := group4_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w5001, some w188,
  some w1483, some w41, none, none, some w17, some w2246, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w3832, some w2078, some w3668, some w160, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group4_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31047701537, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 28327481925, 32369742405, 36883862085, 40926122565, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group4_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149042711, group4_pathWords58, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group4_pathWords58.checked 17910149042711 = true from checked_of_cells (cells := group4_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w107, none, some w1802, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14959, none, some w5001, some w2814,
  some w418, some w41, none, none, some w17, some w2246, some w14958, none, none, some w246, none, some w6176,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w3527, some w22, none, some w503, none, none, none, none, none, none,
  none, some w3832, some w532, some w3668, some w4803, some w3174, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w19262,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24411, none, some w25603, none, none, none, none, none, none,
  none, none, none, some w17912
]
private def group4_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 22659232545, 0, 31047701537, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 22659232530, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 40922850405, 45473796677, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45470585720,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305040695, 0, 2841911607,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841912184
]⟩

private def group4_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149046807, group4_pathWords59, 3, [4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords59.checked 17910149046807 = true from checked_of_cells (cells := group4_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w473, none, some w10467, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w2698, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14859, none, some w2208, none, none, none, some w1902,
  none, some w19122, none, none, none, some w2246, none, none, none, some w27983, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1272, none, some w4619, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11036, none, some w955,
  none, none, none, some w1296, none, some w9158, none, none, none, some w2109, none, none,
  none, some w2243, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17560, none, some w14830,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group4_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591152960530,
  0, 702102787090, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9521685825, 0, 18632700705, 0, 0, 0, 36947060033,
  0, 43881424193, 0, 0, 0, 18632700690, 0, 0, 0,
  36881830770, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349555220, 0, 43796436564, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663315777, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2737268033, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305241620, 0, 2842112532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group4_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149104143, group4_pathWords60, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords60.checked 17910149104143 = true from checked_of_cells (cells := group4_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w5001, some w27985,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w2743, none, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11130, none, some w11219,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group4_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31047701537, 36881835825,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305241380, 0, 2842112292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group4_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149104151, group4_pathWords61, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group4_pathWords61.checked 17910149104151 = true from checked_of_cells (cells := group4_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w666, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, some w665, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w3526, some w2075, some w3157, some w15165,
  some w79, some w41, none, none, some w17, some w51, some w3525, some w692, some w3156, some w6927, some w124, some w88,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, some w1948, some w19074, none, none, none, none, none, none,
  some w232, some w90, none, some w15391, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12503, none,
  none, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group4_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 580985135890,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22672941857, 27186993713, 31229322017, 36311570993,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 40926265650, 45507564562, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 41391572837, 43776444773, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789875350, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452831762, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group4_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149169695, group4_pathWords62, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group4_pathWords62.checked 17910149169695 = true from checked_of_cells (cells := group4_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group4_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w32445, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, some w4201, none, some w32433,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w32432, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, none, some w503, none, some w29235, none, none, none, none,
  none, some w146, none, some w1819, none, some w10326, none, none, none, none, none, none,
  none, some w23, none, some w7968, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, some w472, none, some w4972, none, some w1198,
  none, none, none, none, none, some w1787, none, some w8415, none, some w4758, none, none,
  none, none, none, none, none, some w2143, none, some w12741, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25613
]
private def group4_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 700387334260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 700387195030, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700387194520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43794208884, 0, 0, 0, 0,
  0, 27793174821, 0, 36349554981, 0, 43793221989, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 1737073444, 0, 2271847204, 0, 2844222756, 0, 0, 0,
  0, 0, 1737073445, 0, 2271847205, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 0, 2844213846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841977976
]⟩

private def group4_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149169815, group4_pathWords63, 2, [3, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group4_pathWords63.checked 17910149169815 = true from checked_of_cells (cells := group4_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch19 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group4_seed0, group4_seed1, group4_seed2, group4_seed3, group4_seed4, group4_seed5, group4_seed6, group4_seed7, group4_seed8, group4_seed9, group4_seed10, group4_seed11, group4_seed12, group4_seed13, group4_seed14, group4_seed15, group4_seed16, group4_seed17, group4_seed18, group4_seed19, group4_seed20, group4_seed21, group4_seed22, group4_seed23, group4_seed24, group4_seed25, group4_seed26, group4_seed27, group4_seed28, group4_seed29, group4_seed30, group4_seed31, group4_seed32, group4_seed33, group4_seed34, group4_seed35, group4_seed36, group4_seed37, group4_seed38, group4_seed39, group4_seed40, group4_seed41, group4_seed42, group4_seed43, group4_seed44, group4_seed45, group4_seed46, group4_seed47, group4_seed48, group4_seed49, group4_seed50, group4_seed51, group4_seed52, group4_seed53, group4_seed54, group4_seed55, group4_seed56, group4_seed57, group4_seed58, group4_seed59, group4_seed60, group4_seed61, group4_seed62, group4_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
