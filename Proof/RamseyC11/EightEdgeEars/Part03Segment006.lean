module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part03Segment005


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group11_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w18084, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w8622, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1875, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w8621,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17557, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14821
]
private def group11_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162738977, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304143924, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840867448
]⟩

private def group11_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390876727, group11_pathWords0, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group11_pathWords0.checked 17906390876727 = true from checked_of_cells (cells := group11_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w622, some w1284, some w343, some w474, none, none, none, none,
  none, some w146, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w6171, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2206
]
private def group11_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844206166
]⟩

private def group11_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390876823, group11_pathWords1, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords1.checked 17906390876823 = true from checked_of_cells (cells := group11_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w14, some w1025, some w3398, some w350,
  some w80, some w19255, none, none, some w17, some w51, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w250, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group11_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45456241697, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2271560481, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group11_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906390942263, group11_pathWords2, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group11_pathWords2.checked 17906390942263 = true from checked_of_cells (cells := group11_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, some w7450, none, some w6560, some w354, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, some w13478, none, none, none, none, none, none, some w34, none, none, some w11774,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, none, some w18083, none, none, none, some w350,
  none, some w2302, none, none, none, some w51, none, none, none, some w360, none, some w2397,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5827, none, some w10353, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23372, none, some w295,
  none, none, none, some w250, none, some w14825, none, none, none, some w1498, none, none,
  none, some w1021, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w10088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14819
]
private def group11_pathWords3 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444590543890, 0, 581525189650,
  662372242450, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726407546725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 0, 18127149345, 0, 0, 0, 36345324321,
  0, 45456261921, 0, 0, 0, 18630613554, 0, 0, 0,
  36345324306, 0, 45456261906, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345291540, 0, 45456261908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 693532721, 0, 1164411681, 0, 0, 0,
  2271560481, 0, 2841016369, 0, 0, 0, 1164411666, 0, 0,
  0, 2271560466, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2841016372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859192
]⟩

private def group11_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906399199791, group11_pathWords3, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords3.checked 17906399199791 = true from checked_of_cells (cells := group11_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w2223, none, some w1392, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w18083, some w14, some w1025, some w18441, some w350,
  some w80, some w2302, none, none, some w17, some w51, some w15, some w1043, none, some w360, some w85, some w2397,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w3532, some w1284, some w3285, some w4624, none, none, none, none,
  none, some w87, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group11_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444590543905, 0, 581525189665, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18127149345, 23211909921, 27792851745, 31769244705, 36345324321,
  40926266145, 45456261921, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45456261906, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769243940, 36345324324, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group11_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906399199799, group11_pathWords4, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords4.checked 17906399199799 = true from checked_of_cells (cells := group11_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells5 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w12581, none, some w14824, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group11_pathWords5 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2304144402, 0, 2841015314, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group11_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906391073295, group11_pathWords5, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group11_pathWords5.checked 17906391073295 = true from checked_of_cells (cells := group11_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells6 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, some w5775, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group11_pathWords6 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 2022839382, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group11_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906407588367, group11_pathWords6, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords6.checked 17906407588367 = true from checked_of_cells (cells := group11_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w2356, none, some w2554, some w132, some w15617, none, some w4440, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3330, none, none, none, none, some w8008, some w15555,
  none, some w97, none, some w135, none, none, none, none, none, some w8016, none, none,
  none, none, none, none, none, none, none, none, some w8027, some w15618, some w1513, some w9496,
  none, none, none, none, none, none, none, none, none, some w1679, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w17995, some w18068, some w18148, some w14, some w245, some w3834, some w350,
  some w6145, some w4830, none, none, some w6093, some w5521, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w18147, none, some w15031, some w1742, some w15153, some w5025, some w19253, none, none,
  none, none, some w26573, some w18312, none, some w407, some w343, some w474, none, none, none, none,
  none, some w18313, some w9245, some w284, some w2080, some w588, none, none, none, none, none, none,
  some w11343, some w27648, some w5571, some w3547, none, none, none, none, none, none, none, some w18555,
  none, some w4823, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w15380, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w25587, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11190
]
private def group11_pathWords7 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 311223231265, 0, 444602098465, 508224447265, 568386034225, 0,
  728069730865, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371281078660, 436378609540,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  442939119685, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 489956148310, 568439542390, 662249636950, 700391442550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10607761969, 15725791009, 19484013105, 23211909921, 27188110113, 32285238049, 36345324321,
  40874963505, 45504358177, 0, 0, 15728924274, 19451451954, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 19484013075, 0, 27787629075,
  31764025875, 35524127139, 40874963475, 45454225939, 0, 0, 0, 0, 24061749124,
  27683694932, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27686246469, 30622259269, 36946650981, 41390602309, 43774478181, 0, 0, 0,
  0, 0, 0, 30663083094, 36273629526, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 35527471399, 0, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774346329, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2840889121, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737275990
]⟩

private def group11_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906407653895, group11_pathWords7, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords7.checked 17906407653895 = true from checked_of_cells (cells := group11_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w3446, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w1898, some w683, some w15, some w1043, some w4151, some w360, some w85, some w204,
  none, none, none, some w134, some w9219, some w368, some w2333, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w622, some w10215, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w9385, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w12442, none, some w786,
  none, none, none, some w250, none, none, none, none, none, some w2799, none, none,
  none, some w1021, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015
]
private def group11_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211909906, 27792851730, 31763704082,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211872835, 27792851475,
  31763601827, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31769375012, 36345287460, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646737, 0, 1164413217, 0, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 1164413202, 0, 0,
  0, 2271560466, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452
]⟩

private def group11_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906659246647, group11_pathWords8, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords8.checked 17906659246647 = true from checked_of_cells (cells := group11_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w1044, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w689, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w13455,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w350,
  none, some w1037, none, none, some w950, some w683, some w15, some w1689, some w2444, some w360, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w1166, some w8534, some w123, some w176, none, none,
  none, none, some w787, some w82, some w1332, some w5827, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w90, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17212, some w2799, none, none,
  none, some w894, none, none, none, none, none, some w2800, none, none, none, some w24302,
  none, none, none, none, none, none, none, none, none, some w7794
]
private def group11_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700704725110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36345324321,
  0, 45507564081, 0, 0, 13226113170, 18630611250, 23211909906, 27792851250, 31763569202,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 36344961315, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36345291540, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 832075346, 1164413202, 0, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 2271580691, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692
]⟩

private def group11_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906659246735, group11_pathWords9, 3, [1, 2, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords9.checked 17906659246735 = true from checked_of_cells (cells := group11_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1233, some w2539, some w350,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, some w360, none, some w8601,
  none, none, none, some w6888, none, some w368, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w622, some w10215, none, some w1746, none, none, none, none,
  none, some w146, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14478,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group11_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27792851505, 31763610257, 36345324321,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  36345324306, 0, 43781748306, 0, 0, 0, 17807411475, 0, 27792851475,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 31769375012, 36345287460, 0, 43781748308, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1112963217, 0, 0, 0,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group11_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906122375831, group11_pathWords10, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords10.checked 17906122375831 = true from checked_of_cells (cells := group11_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32509, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w5520, some w14, some w1233, some w6463, some w350,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w5243, some w368, some w2333, some w27734, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w622, some w10215, none, some w6516, none, none, none, none,
  none, some w1479, some w21, some w5013, none, some w1203, none, none, none, none, none, none,
  some w1502, some w23, none, some w1377, none, none, none, none, none, none, none, some w1467,
  some w35, some w29178, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, some w751, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015, none, some w25076,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group11_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700504614520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18681913905, 23211909921, 27792851505, 31713499697, 36345324321,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918035, 27792851475,
  31763601827, 36341831955, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31769375012, 36345287460, 0, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36341627541, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 43781538407, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  2271560241, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452, 0, 2736346660, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group11_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906122377751, group11_pathWords11, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group11_pathWords11.checked 17906122377751 = true from checked_of_cells (cells := group11_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w14904, some w14, some w1233, some w2539, some w350,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, some w360, none, none,
  none, none, none, some w678, none, some w368, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w622, some w10215, some w343, some w29180, none, none, none, none,
  none, some w1479, some w21, some w284, none, some w7973, none, none, none, none, none, none,
  some w1502, some w23, none, some w6171, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29179,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11056,
  none, none, none, some w751, none, some w17908, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10015, none, some w12655,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group11_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17840839217, 23211909921, 27792851505, 31763610257, 36345324321,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611235, 0, 27792851475,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31769375012, 36345287460, 41390601812, 43781547812, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43781538424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618609, 0, 0, 0,
  2271560241, 0, 2841014833, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580452, 0, 2736359204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group11_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906122441239, group11_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group11_pathWords12.checked 17906122441239 = true from checked_of_cells (cells := group11_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, some w1328, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, some w3010, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w2133, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w1268, some w683, some w15, some w26849, none, some w360, some w4361, some w2397,
  none, none, none, some w678, none, some w368, some w7341, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w3532, some w10215, some w3285, some w4624, none, none, none, none,
  none, some w1479, some w21, none, none, some w6525, none, none, none, none, none, none,
  some w1502, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w1467,
  some w170, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group11_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 581519424145, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 726177113410, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 13313205570, 18630611250, 23211909906, 27786319170, 0,
  36345324306, 38982346050, 45456261906, 0, 0, 0, 18630611235, 0, 27792851475,
  31763601795, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31769243940, 36345287460, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 0, 45384697701, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 40853718375, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group11_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906130764311, group11_pathWords13, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords13.checked 17906130764311 = true from checked_of_cells (cells := group11_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w15535, some w2554, some w132, some w1328, none, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, some w1103, none, none, none, none,
  some w5881, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w461, none, none, none, none, none, some w4, none, none,
  some w196, some w7505, none, none, none, none, none, none, some w5, none, none, some w15718,
  none, none, none, none, none, none, none, some w6, none, some w3445, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25921, some w7852, some w14, some w245, some w3834, some w350,
  some w79, some w41, none, none, some w1268, some w26270, some w15, some w258, some w4344, some w360, none, none,
  none, none, none, some w26269, none, some w368, some w6121, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w622, some w10215, none, some w1746, none, none, none, none,
  none, some w1479, some w21, none, some w11459, some w734, none, none, none, none, none, none,
  some w1502, some w23, some w882, some w5581, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w6959, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w10002, none, none, some w3265, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords14 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 371384793745, 444602098465, 508224447265, 581519424145, 0,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 700507972930, 0, 0, 0, 0, 371384785315, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726170634085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643100790, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700643296615, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13497755025, 19451451953, 23211909921, 27188110113, 32285238049, 36345324321,
  40926265905, 45507564577, 0, 0, 13313205570, 19451449650, 23211909906, 27188110098, 32285238034,
  36345324306, 0, 0, 0, 0, 0, 19451449635, 0, 27792851475,
  31769248275, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31769375012, 36345287460, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 38975866725, 43774150501, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390590070, 43790206038, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793282649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777942, 0, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906139152919, group11_pathWords14, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords14.checked 17906139152919 = true from checked_of_cells (cells := group11_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w1554, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w250, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group11_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 40926257460, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271560481, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group11_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682231, group11_pathWords15, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords15.checked 17906927682231 = true from checked_of_cells (cells := group11_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w117, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w172, none, some w5917, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w1690, some w350,
  some w79, some w41, none, none, some w436, some w121, some w15, some w6907, some w1413, some w360, none, some w6523,
  none, none, none, some w9203, none, some w368, none, none, some w16, some w1251, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, none, none, none, none, none, none, none,
  some w479, some w23, none, some w5860, none, none, none, none, none, none, none, some w662,
  some w35, some w187, none, none, none, none, none, none, none, none, some w711, some w6181,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w12681, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581525188900, 0, 702637560100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 32373941329, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611730, 23211909906, 27792708930, 32373937474,
  36345324306, 0, 43914847506, 0, 0, 0, 17739184275, 0, 27792851475,
  0, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43789949046, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45418108536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2744677969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682135, group11_pathWords16, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords16.checked 17906927682135 = true from checked_of_cells (cells := group11_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, none, some w4855, none, some w117, none, none,
  some w26, some w2, some w285, some w477, none, some w4854, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w350,
  some w79, some w141, none, none, some w613, some w121, some w15, some w3831, some w851, some w360, some w124, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w656, some w12877, some w1332, some w6478, some w684, some w1276, none, none, none, none,
  none, some w773, some w86, none, none, none, none, none, none, none, none, none,
  some w832, some w90, none, some w4380, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, none,
  none, some w8412, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group11_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 0, 581525189185, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 0, 581525188930,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15442793490, 18630611730, 23211909906, 27792725010, 32373953554,
  36345324306, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27792847380, 31769375252, 36345295380, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 0,
  0, 2271580946, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group11_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682335, group11_pathWords17, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords17.checked 17906927682335 = true from checked_of_cells (cells := group11_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w141, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w3272, some w622, some w2336, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w250, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w3139,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group11_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27792847140, 31769375012, 36345295140, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271560481, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group11_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682359, group11_pathWords18, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords18.checked 17906927682359 = true from checked_of_cells (cells := group11_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w350,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w522, none, some w368, none, none, some w16, some w176, none, none,
  none, none, some w156, some w3272, some w622, some w2336, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w4749, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 17807411619, 0, 27792851475,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27792847140, 31769375012, 36345295140, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737052961, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927682455, group11_pathWords19, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords19.checked 17906927682455 = true from checked_of_cells (cells := group11_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w204,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w343, some w8622, none, none, none, none,
  none, some w191, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w222, some w23, some w1175, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w8621,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 41390601812, 45456236852, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921805910, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453873784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927747639, group11_pathWords20, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords20.checked 17906927747639 = true from checked_of_cells (cells := group11_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w107, none, some w117, none, none,
  some w26, some w2, some w285, none, none, some w473, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6111, some w11362, some w350,
  some w418, some w1469, none, none, some w613, some w121, some w15, some w12861, some w11361, some w360, some w1091, some w3859,
  none, none, none, none, none, some w368, none, none, some w16, some w93, none, none,
  none, none, some w656, some w9230, some w1332, some w8544, none, some w9397, none, none, none, none,
  none, some w773, some w86, none, none, some w739, none, none, none, none, none, none,
  some w832, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w2681,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w12444, none, none,
  none, none, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, some w10087
]
private def group11_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 591152960530,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27710280737, 31769375297, 36345324321,
  41397146657, 45423678497, 0, 0, 15442793490, 18630611730, 23211909906, 27710280722, 31769375042,
  36345324306, 41397146642, 45423678482, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27271836180, 31769375252, 36866306580, 0, 45456241172, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609847089, 0, 0, 0, 0, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2841015058
]⟩

private def group11_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927813151, group11_pathWords21, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords21.checked 17906927813151 = true from checked_of_cells (cells := group11_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w350,
  some w418, some w141, none, none, some w17, some w121, some w15, some w373, none, some w360, none, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w3272, some w622, some w2812, some w162, some w2901, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group11_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36345324321,
  41397146657, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27792847140, 31769375012, 36866306340, 40926261540, 45456240932, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group11_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927813399, group11_pathWords22, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords22.checked 17906927813399 = true from checked_of_cells (cells := group11_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w973, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w993,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w13217, none, none, none, none, none, none, none, some w286,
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
private def group11_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 45417121142, 0, 0,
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

private def group11_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906928206391, group11_pathWords23, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords23.checked 17906928206391 = true from checked_of_cells (cells := group11_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2223, none, some w4855, some w38, some w847, none, none,
  some w26, some w2, some w285, some w7450, none, some w4854, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w2231,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, none, none, none, some w350,
  none, some w2302, none, none, none, some w121, none, none, none, some w360, none, some w2397,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6478, none, some w10353, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, none, some w5492, none, some w5506, none, none, none, some w1498, none, none,
  none, some w8412, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12571, none, some w12707,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group11_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444590543905, 0, 581525189185, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 444590543890, 0, 581525188930,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 0, 0, 0, 36345324321,
  0, 45456261921, 0, 0, 0, 18630611730, 0, 0, 0,
  36345324306, 0, 45456261906, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345295380, 0, 45456261908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 0,
  2271580961, 0, 2743686177, 0, 0, 0, 1164411666, 0, 0,
  0, 2271580946, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580948, 0, 2839049812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group11_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906936070687, group11_pathWords24, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group11_pathWords24.checked 17906936070687 = true from checked_of_cells (cells := group11_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w2223, none, some w1392, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w18441, some w350,
  some w80, some w2302, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w3532, some w2336, some w3285, some w4624, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w10088,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group11_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444590543905, 0, 581525189665, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769244705, 36345324321,
  40926266145, 45456261921, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769243940, 36345295140, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2841016372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group11_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906936070711, group11_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords25.checked 17906936070711 = true from checked_of_cells (cells := group11_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15030, some w5257, some w350,
  some w1298, some w2302, none, none, some w17, some w121, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w3532, some w2336, some w3285, some w4624, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w13227,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group11_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27786826785, 32273683489, 36345324321,
  39601984545, 45456261921, 0, 0, 15729124674, 18630611730, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769243940, 36345295140, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45456236856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group11_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906936136215, group11_pathWords26, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords26.checked 17906936136215 = true from checked_of_cells (cells := group11_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15030, some w5257, some w350,
  some w1482, some w2302, none, none, some w17, some w121, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w3392, some w3532, some w2812, some w3285, some w2901, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group11_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27786826785, 32273683489, 36345324321,
  40860275745, 45456261921, 0, 0, 15729124674, 18630611730, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27271835940, 31769243940, 36866306340, 40105423140, 45456240932, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group11_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906936201751, group11_pathWords27, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords27.checked 17906936201751 = true from checked_of_cells (cells := group11_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w11677, some w440, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w275, some w350,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1043, some w289, some w360, some w85, some w204,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w12875, some w1705, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1895, some w9125, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, some w24042, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541
]
private def group11_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444623107105, 508292641825, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31768290081, 36345324321,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 31768290066,
  36345324306, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27788914980, 31768260900, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1736786721, 2023047969,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 1985556772, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022909014
]⟩

private def group11_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906961236535, group11_pathWords28, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords28.checked 17906961236535 = true from checked_of_cells (cells := group11_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4575, some w275, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, some w4574, some w289, some w360, none, some w456,
  none, none, none, none, none, some w368, none, none, some w16, some w333, none, none,
  none, none, some w156, some w12875, some w1705, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w13217, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w5508, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group11_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788944161, 31768290081, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788944146, 31768290066,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27788914980, 31768260900, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 45417121142, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2838570072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group11_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906961760791, group11_pathWords29, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords29.checked 17906961760791 = true from checked_of_cells (cells := group11_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w3430, some w172, none, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4575, some w5006, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, some w4574, some w5545, some w360, none, some w456,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w156, some w12875, some w15102, some w2336, none, none, none, none, none, none,
  none, some w191, some w1974, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4541, none, some w612, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group11_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  517100679460, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788944161, 32318792481, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788944146, 32318792466,
  36345324306, 0, 43914847554, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27788914980, 32318763300, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735883657
]⟩

private def group11_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907028345367, group11_pathWords30, 3, [5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group11_pathWords30.checked 17907028345367 = true from checked_of_cells (cells := group11_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, none, some w6560, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w3008, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w116, some w14, some w1025, some w2672, some w350,
  some w80, some w449, none, none, some w613, some w121, some w15, some w1043, some w18445, some w360, some w85, some w88,
  none, none, none, some w134, some w6898, some w1583, some w1166, some w27785, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, none, some w474, none, none, none, none,
  none, some w773, some w86, none, none, some w588, none, none, none, none, none, none,
  some w832, some w90, none, some w9384, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w250, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group11_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581525189650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611745, 23211909921, 27792851745, 31763704097, 36345324321,
  40926266145, 45507564593, 0, 0, 15442793490, 18630611730, 23211909906, 27792851730, 31769375762,
  36345324306, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 27792851235,
  31763540387, 36345291075, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271560481, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group11_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907464553007, group11_pathWords31, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords31.checked 17907464553007 = true from checked_of_cells (cells := group11_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, some w2218, none, none, none, none,
  none, some w146, some w21, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w5492, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group11_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271580961, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group11_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907464553111, group11_pathWords32, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords32.checked 17907464553111 = true from checked_of_cells (cells := group11_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w350,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, some w360, none, some w142,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w3272, some w622, some w2336, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w3414, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w5492, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group11_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27792847140, 31769375012, 36345295140, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271580961, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group11_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907464553239, group11_pathWords33, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group11_pathWords33.checked 17907464553239 = true from checked_of_cells (cells := group11_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1233, some w820, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, some w343, some w1526, none, none, none, none,
  none, some w191, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w5492, none, some w17814, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w25226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17813
]
private def group11_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851505, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271580961, 0, 2744477473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2744477476, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2744468088
]⟩

private def group11_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907464618519, group11_pathWords34, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group11_pathWords34.checked 17907464618519 = true from checked_of_cells (cells := group11_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6111, some w820, some w350,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w360, none, some w456,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group11_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27710280737, 31763634737, 36345324321,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group11_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907464684055, group11_pathWords35, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords35.checked 17907464684055 = true from checked_of_cells (cells := group11_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w820, some w350,
  some w79, some w41, none, none, some w17, some w121, some w15, some w303, none, some w360, none, some w456,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w622, some w2336, none, some w474, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23880, none, some w17513, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group11_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763634737, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36345324306, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 31769375012, 36345295140, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733898532, 0, 2270769444, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group11_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907465077271, group11_pathWords36, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group11_pathWords36.checked 17907465077271 = true from checked_of_cells (cells := group11_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w7450, none, some w453, some w354, some w2405, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11774,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10106, some w691, some w116, some w14, some w18336, none, some w350,
  some w2893, some w2302, none, none, some w613, some w121, some w15, some w26851, some w9263, some w360, some w2815, some w2397,
  none, none, none, some w134, none, some w1583, some w3531, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w8510, some w6478, some w8567, some w10353, none, none, none, none,
  none, some w773, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w832, some w90, some w13075, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, some w8412, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w12707,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14819
]
private def group11_pathWords37 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444590543890, 0, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 27786384705, 0, 36345324321,
  39250781505, 45456261921, 0, 0, 15442793490, 18630611730, 23211909906, 27786826770, 32273683474,
  36345324306, 39601984530, 45456261906, 0, 0, 0, 18630611475, 0, 27792851235,
  31763540355, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769244180, 36345295380, 40105423380, 45456261908, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 40065185910, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 2271580946, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2839049812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859192
]⟩

private def group11_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907472941583, group11_pathWords37, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group11_pathWords37.checked 17907472941583 = true from checked_of_cells (cells := group11_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w15030, some w5257, some w350,
  some w1298, some w2302, none, none, some w17, some w121, some w15, some w6457, none, some w360, some w267, some w2397,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w3532, some w2336, some w3285, some w4624, none, none, none, none,
  none, some w191, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w222, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w5492, none, some w5506, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8413, none, some w12707,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7825
]
private def group11_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27786826785, 32273683489, 36345324321,
  39601984545, 45456261921, 0, 0, 15729124674, 18630611730, 23211909906, 27786908994, 0,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769243940, 36345295140, 40105423140, 45456261924, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271580961, 0, 2743686177, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580964, 0, 2839049812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863032
]⟩

private def group11_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17907472941591, group11_pathWords38, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group11_pathWords38.checked 17907472941591 = true from checked_of_cells (cells := group11_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, some w1091, some w1748,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w93, none, none,
  none, none, some w201, some w9230, some w1332, some w8544, none, some w9397, none, none, none, none,
  none, some w239, some w86, some w2391, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w268,
  some w113, some w8602, none, none, none, none, none, none, none, none, some w337, some w2681,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12580, none, some w10087, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group11_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 41397146642, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27271836180, 31769375252, 36866306580, 0, 45456241172, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789882727, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2304144146, 0, 2841015058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group11_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001554975, group11_pathWords39, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords39.checked 17908001554975 = true from checked_of_cells (cells := group11_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1025, some w320, some w7911,
  some w80, some w1772, none, none, some w17, some w51, some w1174, some w1043, some w328, some w8537, some w85, some w1748,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group11_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27792851745, 31764095777, 36345299745,
  40926266145, 45438366497, 0, 0, 15729124674, 18630613554, 23211885330, 27792851730, 31764095762,
  36345299730, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group11_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001554999, group11_pathWords40, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group11_pathWords40.checked 17908001554999 = true from checked_of_cells (cells := group11_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w1156, some w1025, some w320, some w7911,
  some w80, some w973, none, none, some w17, some w273, some w1174, some w1043, some w328, some w8537, some w85, some w993,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w355, some w15376,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23882, none, some w250, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w12670, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group11_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211885345, 27792851745, 31764095777, 36345299745,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211885330, 27792851730, 31764095762,
  36345299730, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774154104,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733903137, 0,
  2271560481, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2739504982, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group11_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001948215, group11_pathWords41, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group11_pathWords41.checked 17908001948215 = true from checked_of_cells (cells := group11_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w273, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w333, none, none,
  none, none, some w432, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w355, some w2681,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w14450, none, some w12475,
  none, none, none, some w24387, none, none, none, none, none, some w14501, none, none,
  none, some w24386, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14653
]
private def group11_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18648507154, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613771057, 0, 1230402337, 0, 0, 0,
  2303030049, 0, 0, 0, 0, 0, 1230402322, 0, 0,
  0, 2303030034, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304192804
]⟩

private def group11_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908002079255, group11_pathWords42, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords42.checked 17908002079255 = true from checked_of_cells (cells := group11_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w299, some w440, some w70, none, some w13, none, none,
  none, some w2, none, some w298, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w11758,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1156, some w1025, some w7346, some w7911,
  some w80, some w41, none, none, some w17, some w51, some w1174, some w1043, some w7345, some w8537, some w85, some w204,
  none, none, none, none, some w280, some w368, some w2599, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w406, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w5579, none, none, none, none, none, none, none, some w115,
  some w35, some w10327, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9125, some w250, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w351, none, none, none, none, none, none,
  none, none, none, some w25033
]
private def group11_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444617827105, 508292641825, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700386465910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211885345, 27792851745, 31768265505, 36345299745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211885330, 27792851730, 31768265490,
  36345299730, 40926266130, 45507564594, 0, 0, 0, 0, 23211885075, 27792851475,
  31768265235, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793352039, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023047969,
  2271560481, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735884632
]⟩

private def group11_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908034978359, group11_pathWords43, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords43.checked 17908034978359 = true from checked_of_cells (cells := group11_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w51, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, some w134, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w73, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12475,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group11_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630613554, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1230402337, 0, 0, 0,
  2304144161, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group11_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908538425879, group11_pathWords44, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group11_pathWords44.checked 17908538425879 = true from checked_of_cells (cells := group11_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, some w134, some w280, some w368, none, some w3403, some w16, some w333, none, none,
  none, none, some w432, some w3975, some w622, some w4591, none, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w355, some w11565,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w11120, none, some w9161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w11180, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group11_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 18630611475, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27742843172, 31769375012, 36332777764, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774461304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2270798628, 0, 2737407828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2735903830, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group11_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908538819095, group11_pathWords45, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords45.checked 17908538819095 = true from checked_of_cells (cells := group11_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w616, none, none,
  some w26, some w2, some w5057, some w7450, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w7510, none, none, none, none, none, some w31, none, none,
  none, some w9504, none, none, none, none, none, none, some w34, none, none, some w11774,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w7015, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25755, some w130, some w14943, some w14, some w26853, some w1995, some w350,
  some w1980, some w2302, none, none, some w26011, some w14942, some w15, some w9232, some w2119, some w360, some w1997, some w2397,
  none, none, none, none, some w3146, some w1583, none, some w18624, some w123, some w93, none, none,
  none, none, some w201, some w82, some w8510, some w3988, some w8567, some w10353, none, none, none, none,
  none, some w239, some w86, none, some w18817, some w15453, none, none, none, none, none, none,
  some w232, some w90, some w13075, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w24211, none, some w8443, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14819
]
private def group11_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 444590543890, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 727300190740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726942320485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727259953270, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700638123640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9537214785, 15729124673, 19686458145, 23211909921, 27786908993, 31764087585, 36345324321,
  39819117345, 45456261921, 0, 0, 15156483090, 19686458130, 23211909906, 27786908690, 31764087570,
  36345324306, 39819117330, 45456261906, 0, 0, 0, 0, 23211884835, 27792851235,
  0, 36345299235, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769244180, 36345324308, 40105423380, 45456261908, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 39747553125, 45433980773, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40065185910, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2208912402, 0, 2743686162, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859192
]⟩

private def group11_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908009812495, group11_pathWords46, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group11_pathWords46.checked 17908009812495 = true from checked_of_cells (cells := group11_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w121, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w92, none, none,
  none, none, some w156, some w3392, some w622, some w2812, none, some w2901, none, none, none, none,
  none, some w191, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w14450, none, some w12475,
  none, none, none, some w4543, none, none, none, none, none, some w14501, none, none,
  none, some w12580, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8419
]
private def group11_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 18630611730, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27271835940, 31769375012, 36866306340, 0, 45456240932, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 613771057, 0, 1230402337, 0, 0, 0,
  2304144161, 0, 0, 0, 0, 0, 1230402322, 0, 0,
  0, 2304144146, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304144164
]⟩

private def group11_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17909075296791, group11_pathWords47, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords47.checked 17909075296791 = true from checked_of_cells (cells := group11_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w117, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2972, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w2971, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w368, none, some w3403, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7759, none, some w4116,
  none, none, none, some w10014, none, none, none, none, none, some w7768, none, none,
  none, some w17510, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17513
]
private def group11_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27737563937, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27737563922, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27792851475,
  0, 36345299475, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609716529, 0, 1165529889, 0, 0, 0,
  2270466849, 0, 0, 0, 0, 0, 1165529874, 0, 0,
  0, 2270466834, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2270769444
]⟩

private def group11_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17909075690007, group11_pathWords48, 3, [0, 1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords48.checked 17909075690007 = true from checked_of_cells (cells := group11_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w117, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2400,
  some w112, some w172, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6906, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w6905, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w368, some w2599, some w3403, some w16, some w92, none, none,
  none, none, some w156, some w12875, some w1705, some w2336, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w5579, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w23893, none, none, none, none, none, none, none, some w2064, none, some w23892,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208
]
private def group11_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444623106340,
  508292641060, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788612385, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788612370, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27792851475,
  31768265235, 36345299475, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27788914980, 31768260900, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774154838, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1736807201, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1736807186,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828
]⟩

private def group11_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17909108720151, group11_pathWords49, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords49.checked 17909108720151 = true from checked_of_cells (cells := group11_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, none, none, some w69, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, some w320, some w1323,
  none, some w2765, none, none, some w613, some w121, some w15, some w1689, some w328, some w1333, some w124, some w88,
  none, none, none, some w134, some w3146, some w1583, some w1166, some w1574, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1332, some w6478, none, some w474, none, none, none, none,
  none, some w773, some w86, none, none, some w588, none, none, none, none, none, none,
  some w832, some w90, none, some w1770, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w5492, none, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7794, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group11_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519909650,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 31764095777, 36344992545,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 27792851250, 31764095762,
  36344992530, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 27792851235,
  31763540387, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31769375252, 36345295380, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271580961, 0, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271580692, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group11_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17909612036623, group11_pathWords50, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords50.checked 17909612036623 = true from checked_of_cells (cells := group11_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w884, none, some w10426, none, some w13, none, none,
  none, some w2, none, some w1491, none, some w19646, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w5898, none, some w667, none, none, none, none, none, some w1800, none, some w31439,
  none, none, none, none, none, none, none, none, some w2908, none, none, none,
  none, none, none, none, none, none, none, some w2914, none, some w32570, none, none,
  none, none, none, none, none, none, some w2921, none, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w436, some w51, some w15, none, some w917, none, some w85, some w1132,
  none, none, none, none, none, none, some w297, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w1131, none, none, none, none,
  none, some w400, some w27264, some w5015, none, none, none, none, none, none, none, none,
  some w479, some w13038, none, none, none, none, none, none, none, none, none, some w662,
  some w13134, some w7419, none, none, none, none, none, none, none, none, some w711, some w13184,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8454
]
private def group11_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690801745, 0, 581592884305, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 581592892690,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581592883540, 0, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 581592891925, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 701188368775, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32369885970,
  0, 40926266130, 45507563826, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837078037, 36349555221, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946846038, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41393722727, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841973540
]⟩

private def group11_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148907639, group11_pathWords51, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords51.checked 17910148907639 = true from checked_of_cells (cells := group11_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w990, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w11581, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 581592896545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843217799, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148909879, group11_pathWords52, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords52.checked 17910148909879 = true from checked_of_cells (cells := group11_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, some w1972, some w4343, some w18633,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w1994, some w319, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, some w11581, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w17295, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w1476, none, none,
  none, none, none, none, none, none, none, some w8415
]
private def group11_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 27793175841, 31837082657, 36349556001,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843217799, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1411815985, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271847205
]⟩

private def group11_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148909975, group11_pathWords53, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords53.checked 17910148909975 = true from checked_of_cells (cells := group11_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, some w990, none, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, some w7467, none, some w2472, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w15116, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w1035, some w27367, some w607, some w3410, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w7891, some w1272, some w684, some w546, none, none, none, none,
  none, some w239, some w7354, some w2978, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11111, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group11_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 581592896545, 0,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 581592896530,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32369759265, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32369759250,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369881620, 36349555220, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36349555013, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117586, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group11_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148911903, group11_pathWords54, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords54.checked 17910148911903 = true from checked_of_cells (cells := group11_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w990, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w12504, none, none, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, some w6429
]
private def group11_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 581592896545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1452946465, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2841842245
]⟩

private def group11_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148911927, group11_pathWords55, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group11_pathWords55.checked 17910148911927 = true from checked_of_cells (cells := group11_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w59, some w10426, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, some w2929, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2910, some w5898, none, some w667, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, none, some w1297, some w188,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w3836, none, some w7943, some w1132,
  none, none, none, none, none, none, some w297, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w165, none, none, none, none,
  none, some w400, some w2078, some w5015, some w160, some w2766, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w7419, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, none, none, some w8454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517983327265, 581592884305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 728120890690, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983326500, 581592883540, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 0, 32369885745, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373957906,
  0, 40926123330, 45507563826, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32369742405, 36349555221, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43789937031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 0, 0, 2841973540, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148911703, group11_pathWords56, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group11_pathWords56.checked 17910148911703 = true from checked_of_cells (cells := group11_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w1994, some w319, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148913815, group11_pathWords57, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group11_pathWords57.checked 17910148913815 = true from checked_of_cells (cells := group11_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w902, some w4355,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w917, none, some w85, some w1349,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w9126, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32369885970,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023113505,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148919863, group11_pathWords58, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group11_pathWords58.checked 17910148919863 = true from checked_of_cells (cells := group11_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w1039, none, some w801, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w13443, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, none, some w2211, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w1541, none, none, some w165, none, none, none, none,
  none, none, some w11388, none, none, some w897, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4618, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w3509, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w8407, none, none, some w1051,
  none, none, none, none, none, none, some w17467, none, none, some w4326, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25035
]
private def group11_pathWords59 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 700387191175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 0, 32373957665, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32373957924, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 32373957669, 0, 0, 45507555621, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1416209185, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 2023108900, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 2023108901, 0, 0, 2844222245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735887463
]⟩

private def group11_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148919959, group11_pathWords59, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group11_pathWords59.checked 17910148919959 = true from checked_of_cells (cells := group11_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group11_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group11_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148921879, group11_pathWords60, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group11_pathWords60.checked 17910148921879 = true from checked_of_cells (cells := group11_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4137, some w14, some w2493, some w1297, some w27659,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w319, some w277, some w297, some w5824, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5543, some w503, some w343, some w4619, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w5858, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w17326, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, none,
  none, none, none, none, none, none, none, some w8415
]
private def group11_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18632700465, 23211909921, 27153439281, 32369885745, 36278016561,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22588918179, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1452831281, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271847205
]⟩

private def group11_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148975255, group11_pathWords61, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group11_pathWords61.checked 17910148975255 = true from checked_of_cells (cells := group11_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14910, some w14, some w1688, some w4343, some w1575,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w2743, some w319, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w1195, none, none, none, none, none, none, none, some w1468,
  some w35, some w11581, none, none, none, none, none, none, none, none, some w1711, some w13229,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w23650, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w1476, none, none,
  none, none, none, none, none, none, none, some w24415
]
private def group11_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583480097, 23211909921, 27173422881, 31837082657, 36946929441,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18632700435, 22588918179, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843217799, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45471699576,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1403610913, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2305237301
]⟩

private def group11_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148975383, group11_pathWords62, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group11_pathWords62.checked 17910148975383 = true from checked_of_cells (cells := group11_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group11_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w990, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w2246, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group11_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581592896545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18632700690, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group11_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149038903, group11_pathWords63, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group11_pathWords63.checked 17910149038903 = true from checked_of_cells (cells := group11_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch59 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group11_seed0, group11_seed1, group11_seed2, group11_seed3, group11_seed4, group11_seed5, group11_seed6, group11_seed7, group11_seed8, group11_seed9, group11_seed10, group11_seed11, group11_seed12, group11_seed13, group11_seed14, group11_seed15, group11_seed16, group11_seed17, group11_seed18, group11_seed19, group11_seed20, group11_seed21, group11_seed22, group11_seed23, group11_seed24, group11_seed25, group11_seed26, group11_seed27, group11_seed28, group11_seed29, group11_seed30, group11_seed31, group11_seed32, group11_seed33, group11_seed34, group11_seed35, group11_seed36, group11_seed37, group11_seed38, group11_seed39, group11_seed40, group11_seed41, group11_seed42, group11_seed43, group11_seed44, group11_seed45, group11_seed46, group11_seed47, group11_seed48, group11_seed49, group11_seed50, group11_seed51, group11_seed52, group11_seed53, group11_seed54, group11_seed55, group11_seed56, group11_seed57, group11_seed58, group11_seed59, group11_seed60, group11_seed61, group11_seed62, group11_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group12_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w26989, some w4343, some w27997,
  some w418, some w141, none, none, some w17, some w2246, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w3527, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w3174, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w13228,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14827
]
private def group12_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 28327498785, 31837082657, 36883878945,
  41397146657, 45507564321, 0, 0, 15729124674, 18632700690, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23245304100,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471634296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841977720
]⟩

private def group12_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149038999, group12_pathWords0, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords0.checked 17910149038999 = true from checked_of_cells (cells := group12_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w68,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w17, some w2246, some w15, none, some w917, some w246, some w85, some w204,
  none, none, none, none, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w582, some w503, some w1239, some w1196, none, none, none, none,
  none, some w3832, some w532, some w3668, some w1182, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17435, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w11217
]
private def group12_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 32369885970,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 32373941844, 36349554980, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 40926057285, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1989817377,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841777016
]⟩

private def group12_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149040695, group12_pathWords1, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords1.checked 17910149040695 = true from checked_of_cells (cells := group12_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w107, none, some w1802, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3717, none, some w32605, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w26986, some w5001, some w27995,
  some w418, some w41, none, none, some w436, some w2246, some w15, some w26985, some w10179, some w3670, none, some w29354,
  none, none, none, some w26123, none, none, some w297, none, some w16, some w1251, none, none,
  none, none, some w3527, some w22, some w27083, some w503, some w6949, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, some w3174, none, none, none, none, none, none,
  some w479, some w23, some w181, some w3416, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w29855,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11130, none, some w11219,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25609
]
private def group12_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 591152959780, 0, 702102786340, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 28327486545, 31047701537, 36883866705,
  41397146657, 45507564577, 0, 0, 15729124626, 18632700690, 23211909906, 28327482690, 31837066562,
  36947059986, 0, 43881424146, 0, 0, 0, 17739192435, 0, 0,
  32369885715, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23245304100,
  27793174820, 31047700772, 36349554980, 41397145892, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 40922850390, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471572856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305241380, 0, 2842112292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841973624
]⟩

private def group12_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149038679, group12_pathWords2, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group12_pathWords2.checked 17910149038679 = true from checked_of_cells (cells := group12_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w705, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w5001, some w1586,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w1994, some w319, none, some w297, none, some w16, some w176, none, none,
  none, none, some w3527, some w22, some w5543, some w503, some w1239, some w19121, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w3174, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w13228,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w11130, none, some w11219,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24412, none, some w25611, none, none, none, none, none, none,
  none, none, none, some w11217
]
private def group12_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31047701537, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18562386339, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23245304100,
  27793174820, 31837065812, 36349554980, 40922850900, 43881424164, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471634296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2305241380, 0, 2842112292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305106231, 0, 2841977143,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841777016
]⟩

private def group12_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149040791, group12_pathWords3, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords3.checked 17910149040791 = true from checked_of_cells (cells := group12_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells4 : List (Option (WordWitness 10)) := [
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
  some w9984, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17912
]
private def group12_pathWords4 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 1452831521, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841912184
]⟩

private def group12_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149046807, group12_pathWords4, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords4.checked 17910149046807 = true from checked_of_cells (cells := group12_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, some w666, none, some w8747, none, none,
  some w26, some w2, some w285, some w83, none, some w665, none, some w32585, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, none, some w700,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w32865, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, none, none, some w3526, none, none, some w8547,
  none, some w8626, none, none, none, none, some w3525, none, none, some w8546, none, some w8625,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8545, none, some w8624, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w29856,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w14524, none, none, some w1296, none, some w6869, none, none, none, none, some w12503, none,
  none, some w2243, none, some w10069, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w24416, none, some w25630, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group12_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 580985135905, 0,
  701532501025, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 580985135890,
  0, 701532501010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727547253880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 0, 0, 22672941857, 0, 0, 36883944225,
  0, 45473878817, 0, 0, 0, 0, 22672941842, 0, 0,
  36883944210, 0, 45473878802, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36883931445, 0, 45473866037, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471700088,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1452831777, 0, 0,
  2271847201, 0, 2740352033, 0, 0, 0, 0, 1452831762, 0,
  0, 2271847186, 0, 2740352018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2305245493, 0, 2842116405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group12_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149169951, group12_pathWords5, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords5.checked 17910149169951 = true from checked_of_cells (cells := group12_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w666, none, some w13, none, none,
  none, some w2, none, some w83, none, some w665, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w6228, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, some w9201, some w9214, some w8481, some w9243, some w902, some w8547,
  some w80, some w8626, none, none, some w17, some w9213, some w8480, some w9242, some w917, some w8546, some w85, some w8625,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w9241, some w532, some w8545, some w896, some w8624, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w9306,
  some w35, some w9398, none, none, none, none, none, none, none, none, some w10261, some w13230,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12504, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17561, none, some w17915, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17913
]
private def group12_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 580985135905, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 14337733665, 19202986785, 23245308705, 28327564065, 32369885985, 36883944225,
  40926266145, 45473878817, 0, 0, 15729124674, 19202986770, 23245308690, 28327564050, 32369885970,
  36883944210, 40926266130, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327551285, 31837065797, 36883931445, 41390589797, 45473866037, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390589287, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45471704184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452946465, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2305245749, 0, 2842116661, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841982072
]⟩

private def group12_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149169975, group12_pathWords6, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords6.checked 17910149169975 = true from checked_of_cells (cells := group12_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w666, none, some w8747, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w4433, none, none, none, none, none, none, some w5, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w157, none, none,
  none, none, none, none, none, none, some w429, some w6228, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w25840, some w9201, some w9214, some w3526, some w9243, some w3157, some w8547,
  some w4372, some w8626, none, none, some w17, some w9213, some w3525, some w9242, some w3156, some w8546, none, some w8625,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w9241, some w532, some w8545, some w3679, some w8624, none, none, none, none, none, none,
  some w1283, some w23, some w5843, some w6969, none, none, none, none, none, none, none, some w9306,
  some w2024, some w9398, none, none, none, none, none, none, none, none, some w10261, some w13230,
  none, none, none, none, none, none, none, none, none, some w10334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14524, none, none, some w1296, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17561, none, some w17915, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25162
]
private def group12_pathWords7 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 580985135905, 0,
  701532501025, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700388575045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10360407345, 14337733665, 19202986785, 22672941857, 28327564065, 31229322017, 36883944225,
  41395057697, 45473878817, 0, 0, 15729124674, 19202986770, 22672941842, 28327564050, 31229322002,
  36883944210, 0, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327551285, 31837065797, 36883931445, 41390597957, 45473866037, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390597447, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45471704184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845306249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831777, 0, 0,
  2271847201, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2305245749, 0, 2842116661, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740331640
]⟩

private def group12_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149171991, group12_pathWords7, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords7.checked 17910149171991 = true from checked_of_cells (cells := group12_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w666, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w665, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14963, some w3389, some w3157, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w14962, some w5529, some w3156, some w607, some w1621, some w88,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w546, none, none, none, none,
  none, some w239, some w7354, some w2978, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1923, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w29854,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12503, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14826
]
private def group12_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 580985135905, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 580985135890,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675022625, 26752873505, 31229322017, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675022610, 26752873490, 31229322002,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36349555013, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45469537400,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452831762, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2841846085
]⟩

private def group12_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149173791, group12_pathWords8, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords8.checked 17910149173791 = true from checked_of_cells (cells := group12_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w666, none, some w208, none, none,
  none, some w2, none, some w83, none, some w665, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w6228, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, some w9201, some w9214, some w14963, some w9243, some w3157, some w8547,
  some w1646, some w8626, none, none, some w17, some w9213, some w14962, some w9242, some w3156, some w8546, some w1621, some w8625,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w165, none, none, none, none,
  none, some w9241, some w2078, some w8545, some w160, some w8624, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w9306,
  some w35, some w9398, none, none, none, none, none, none, none, none, some w10261, some w19261,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4313, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17559, none, some w17910, none, none, none, none, none, none,
  none, none, none, some w25600
]
private def group12_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 580985135905, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 14337733665, 19202986785, 22675022625, 28327564065, 31229322017, 36883944225,
  40924177185, 45473878817, 0, 0, 15729124674, 19202986770, 22675022610, 28327564050, 31229322002,
  36883944210, 40924177170, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 28327551285, 32369742405, 36883931445, 40926122565, 45473866037, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390589287, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45469475960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117601,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2304971335, 0, 2841842247,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841846904
]⟩

private def group12_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149174039, group12_pathWords9, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords9.checked 17910149174039 = true from checked_of_cells (cells := group12_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w666, none, some w13, none, none,
  none, some w2, none, some w83, none, some w665, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w8481, some w448, some w902, some w13022,
  some w80, some w13235, none, none, some w17, some w2246, some w8480, some w692, some w917, some w13021, some w85, some w13234,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, none, none, none, none, none,
  none, some w3832, some w532, some w3668, some w896, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9984, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10089
]
private def group12_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 580985135905, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23245308705, 27793175585, 32369885985, 36881855265,
  40926266145, 45471789857, 0, 0, 15729124674, 18632700690, 23245308690, 27186993714, 32369885970,
  36881855250, 40926266130, 45471789842, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41390589797, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831521, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985912
]⟩

private def group12_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149300791, group12_pathWords10, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords10.checked 17910149300791 = true from checked_of_cells (cells := group12_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w666, none, some w1802, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w68,
  none, some w4433, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w186, none, some w157, none, none,
  none, none, none, none, none, none, some w429, some w1533, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w3526, some w6106, some w3157, some w13022,
  some w418, some w13235, none, none, some w17, some w2246, some w3525, some w692, some w3156, some w13021, none, some w13234,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w582, some w503, some w1239, some w4184, none, none, none, none,
  none, some w3832, some w532, some w3668, some w3679, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w2024, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9984, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11217
]
private def group12_pathWords11 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 580985135905, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700388575045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 22672941857, 26381687345, 31229322017, 36881855265,
  41397146657, 45471789857, 0, 0, 15729124674, 18632700690, 22672941842, 27186993714, 31229322002,
  36881855250, 0, 45471789842, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 32373941844, 36349554980, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41390597957, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390597447, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831521, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841777016
]⟩

private def group12_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149302807, group12_pathWords11, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords11.checked 17910149302807 = true from checked_of_cells (cells := group12_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w627, some w990, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w1190, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w18085, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w15276, some w9399, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w15467,
  none, none, none, none, none, none, none, none, none, some w10333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, some w772, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group12_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 508219267105, 581592896545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586050885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162808865, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40391283525, 45474128181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471772968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843225449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 2557891361, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group12_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153102135, group12_pathWords12, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords12.checked 17910153102135 = true from checked_of_cells (cells := group12_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w100, some w2308, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1607, some w1039, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w9204, some w14, some w1972, some w4343, some w18633,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w12784, some w3970, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w146, some w532, some w1819, some w282, some w9399, none, none, none, none, none, none,
  some w159, some w23, some w2216, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w10333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group12_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690813985, 516005730865, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  515953563220, 581592879700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17858730545, 23211909921, 27793175841, 31837082657, 36349556001,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18564475299, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41390606181, 45474128181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843225449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group12_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153102231, group12_pathWords13, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords13.checked 17910153102231 = true from checked_of_cells (cells := group12_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1607, some w1039, some w62, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w12784, some w3970, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group12_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  515953563220, 581592879700, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18564475299, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group12_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153106071, group12_pathWords14, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group12_pathWords14.checked 17910153106071 = true from checked_of_cells (cells := group12_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, some w11692, none, some w443, some w4662, none, none,
  some w26, some w2, some w11637, none, some w624, some w473, some w527, some w10467, none, none, none, none,
  some w11636, none, some w11691, none, none, some w56, none, none, none, none, some w27, none,
  some w1607, none, some w62, some w1191, none, none, none, none, none, some w31, none, some w846,
  none, some w32600, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w31234, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, some w13486, none, none, none, none,
  none, none, none, none, none, some w32601, none, none, none, none, none, none,
  none, none, none, none, none, some w14859, none, some w2208, none, none, none, none,
  some w6490, some w1204, none, none, none, some w2246, none, none, none, none, some w1091, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1921, some w29346, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w23364, none, some w955,
  none, none, none, none, some w24843, some w25200, none, none, none, some w2109, none, none,
  none, none, some w398, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12630, some w14830,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group12_pathWords15 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 515994379585, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 361107122050, 0, 508216715650, 591152960530,
  662251595650, 702102787090, 0, 0, 0, 0, 361088117155, 0, 515954272675,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515953563220, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 702069350725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 558686968375, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 727548240760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702095115625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9521685825, 0, 18632700705, 0, 0, 0, 0,
  40839374145, 43797407041, 0, 0, 0, 18632700690, 0, 0, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40837019220, 43879334420, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 678861361, 0, 1164550945, 0, 0, 0,
  0, 2587321665, 2742458401, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 2557891602, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587329044, 2842112532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group12_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153232911, group12_pathWords15, 2, [0, 1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords15.checked 17910153232911 = true from checked_of_cells (cells := group12_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w2685, some w1, some w3, some w1604, some w84, some w2308, some w666, none, some w8747, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w2703, none, none, none, none, none, none, some w5, none, some w260, some w700,
  none, none, none, none, none, none, none, some w2693, none, some w1780, none, none,
  none, none, none, none, none, none, some w8, some w32868, none, none, none, none,
  none, none, none, none, none, some w1496, none, none, none, none, none, none,
  none, none, none, none, none, some w25859, some w9201, some w9214, some w3526, some w9243, some w3157, some w8547,
  some w4372, some w8626, none, none, some w17, some w9213, some w3525, some w9242, some w3156, some w8546, none, some w8625,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w9241, some w532, some w8545, some w1922, some w8624, none, none, none, none, none, none,
  some w9247, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w9306,
  some w35, some w9398, none, none, none, none, none, none, none, none, some w28413, some w29873,
  none, none, none, none, none, none, none, none, none, some w19102, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4313, some w1296, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753, none, some w25615, none, none, none, none, none, none,
  none, none, none, some w25614
]
private def group12_pathWords16 : PathTable 10 := ⟨#[
  0, 173750524465, 251665994785, 298089816865, 361456114225, 434991899425, 516005730865, 580985135905, 0,
  701532501025, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700390664005, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 558675617095, 0, 700390663495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727582060840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390524265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10895181105, 14337733665, 19202986785, 22672941857, 28327564065, 31229322017, 36883944225,
  41395057697, 45473878817, 0, 0, 15729124674, 19202986770, 22672941842, 28327564050, 31229322002,
  36883944210, 0, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327551285, 31837065797, 36883931445, 41390606149, 45473866037, 0, 0, 0,
  0, 0, 0, 31181087574, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390589287, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40387293480, 45473878824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797398889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117601,
  2271847201, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2841981511,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841981224
]⟩

private def group12_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153364247, group12_pathWords16, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords16.checked 17910153364247 = true from checked_of_cells (cells := group12_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, none, some w1561, some w11, none, none,
  none, some w2, none, none, some w15595, none, some w1396, none, none, none, none, none,
  some w15523, none, some w15592, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w598, none, none, none, none, none, none, some w4, some w30986, some w68,
  none, some w15760, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26088, none, some w14, none, some w1297, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w3970, none, some w297, none, none, some w29858, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, none, none, some w15469, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2398, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  some w8382, none, some w2142, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23659, none, some w24022, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24056, none, none, some w8458, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 515725944130, 0,
  662255920450, 0, 0, 0, 0, 0, 361339775395, 0, 515702614435,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 509393076805, 581592879685, 0, 727585993285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15726887553, 0, 23211909921, 0, 32369885745, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 0, 45471770643, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 0, 0, 45474124357, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 1411947057, 0, 2023117857,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1411484067,
  0, 1985226771, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989677637, 0, 0, 2843816517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910155198999, group12_pathWords17, 2, [0, 2, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords17.checked 17910155198999 = true from checked_of_cells (cells := group12_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w646, some w990, some w38, some w3889, none, none,
  some w26, some w2, some w285, some w477, some w7460, some w7467, some w354, some w32871, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w11364, some w2809,
  some w10262, some w141, none, none, some w17, some w51, some w15, some w1035, some w27257, some w7362, some w28414, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w7891, some w1272, some w684, some w7989, none, none, none, none,
  none, some w239, some w7349, some w2978, some w7391, some w10354, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2257,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1615, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group12_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 516379005970, 581592896530,
  662372242450, 727586133010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 31834985505, 35342668833,
  40391365665, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31834985490,
  35342668818, 40391365650, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369881620, 36349555220, 40926261780, 45474132500, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 36349555013, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2557891346, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group12_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157296415, group12_pathWords18, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords18.checked 17910157296415 = true from checked_of_cells (cells := group12_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w646, some w990, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w902, some w4355,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w7776, none, none, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, some w1194
]
private def group12_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 516379005985, 581592896545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450718241, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843939397
]⟩

private def group12_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157296439, group12_pathWords19, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group12_pathWords19.checked 17910157296439 = true from checked_of_cells (cells := group12_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w11364, some w2809,
  some w10262, some w141, none, none, some w17, some w51, some w15, some w373, some w4152, some w2756, some w267, some w142,
  none, none, none, some w522, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2590
]
private def group12_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 31834985505, 35342668833,
  40391365665, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32273687874,
  36349556034, 41398265154, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841981220
]⟩

private def group12_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157296535, group12_pathWords20, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords20.checked 17910157296535 = true from checked_of_cells (cells := group12_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w6229, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w12927, some w2809,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, some w4152, none, some w267, none,
  none, none, none, some w1994, some w319, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w12928, some w503, some w1555, some w2902, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w2142, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17434, none, none, some w9180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group12_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 727586116180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32273687841, 35342668833,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32273687844, 36349554980, 41398265124, 45474132260, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117857,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989685540, 0, 0, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group12_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157298327, group12_pathWords21, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords21.checked 17910157298327 = true from checked_of_cells (cells := group12_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w646, none, some w38, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w902, some w4355,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w917, none, some w85, some w1349,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w2257,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w9126, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14587, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6432
]
private def group12_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 516379005985, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32369885970,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 2023113505,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989685829, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944039
]⟩

private def group12_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157304375, group12_pathWords22, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group12_pathWords22.checked 17910157304375 = true from checked_of_cells (cells := group12_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w646, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w18468, some w2809,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, some w4152, none, some w267, none,
  none, none, none, none, some w319, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w503, none, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w321, some w23, none, some w192, none, none, none, none, none, none, none, some w376,
  some w170, some w2000, none, none, none, none, none, none, none, none, some w509, some w2257,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w2142, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14587, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group12_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32273687585, 35342668833,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 2023117857,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989685829, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group12_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157306391, group12_pathWords23, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group12_pathWords23.checked 17910157306391 = true from checked_of_cells (cells := group12_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1825, some w84, some w646, some w666, some w38, some w1936, none, none,
  some w26, some w2, some w30454, some w83, some w7460, some w665, some w354, some w1935, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w12812, some w18388, some w12896, some w2809,
  some w13081, some w283, none, none, some w17, some w51, some w12811, some w27006, some w12895, some w7362, some w13080, some w771,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w7989, none, none, none, none,
  none, some w239, some w7349, some w2978, some w7391, some w10354, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2257,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12503, none,
  none, none, none, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group12_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371954578465, 434991899425, 516379005985, 580985135905, 662372242465,
  727548658465, 0, 0, 251665994770, 298089816850, 371954578450, 434991899410, 516379005970, 580985135890,
  662372242450, 727548658450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22672933665, 28357194785, 31229313825, 35342668833,
  40353891105, 43896951841, 0, 0, 15729124674, 18630613554, 22672933650, 28357194770, 31229313810,
  35342668818, 40353891090, 43896951826, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45474132500, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 36349555013, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452831762, 0,
  0, 0, 0, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group12_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157558303, group12_pathWords24, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords24.checked 17910157558303 = true from checked_of_cells (cells := group12_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1825, some w84, some w646, some w666, some w38, some w1936, none, none,
  none, some w2, none, some w83, none, some w665, none, some w1935, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w6228, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, some w9201, some w9214, some w12812, some w9243, some w12896, some w8547,
  some w13081, some w8626, none, none, some w17, some w9213, some w12811, some w9242, some w12895, some w8546, some w13080, some w8625,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w9241, some w2497, some w8545, some w2503, some w8624, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w9306,
  some w170, some w9398, none, none, none, none, none, none, none, none, some w10261, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w24609, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group12_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371954578465, 434991899425, 516379005985, 580985135905, 662372242465,
  727548658465, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 727548658450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 14337733665, 19202986785, 22672933665, 28327564065, 31229313825, 36883944225,
  40353891105, 45473878817, 0, 0, 15729124674, 19202986770, 22672933650, 28327564050, 31229313810,
  36883944210, 40353891090, 45473878802, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 28327551285, 31834968645, 36883931445, 40391348805, 45473866037, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 40853718375, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2524205857, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522095928,
  2841985592, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group12_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157558551, group12_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords25.checked 17910157558551 = true from checked_of_cells (cells := group12_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w11692, none, some w443, none, none, none,
  some w26, some w2, some w11637, none, some w7460, none, some w354, some w50, none, none, none, none,
  some w11636, none, some w11691, none, none, some w56, none, none, none, none, some w27, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w31, some w30987, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25852, some w130, some w12791, some w14, none, some w18469, some w12966,
  some w2344, some w1204, none, none, none, some w51, some w15, some w1224, some w1846, some w7362, some w124, some w771,
  none, none, none, some w14896, none, some w755, some w1817, some w12965, some w123, some w93, none, none,
  none, none, some w26506, some w82, some w27265, some w1272, some w584, some w7989, none, none, none, none,
  none, some w27004, some w7349, some w2978, some w7391, some w13237, none, none, none, none, none, none,
  some w232, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w337, some w15465,
  none, none, none, none, none, none, none, none, none, some w29358, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group12_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 515994379585, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107122050, 0, 516379005970, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361088117155, 0, 515954272675,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509393510725, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10798851393, 15729124673, 18632816673, 23211909921, 0, 32273687873, 34958042433,
  41398265153, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 17490733475, 0, 27180304803,
  32369885475, 34917935523, 40926265635, 45507564563, 0, 0, 0, 0, 23247159828,
  27793175060, 31837094420, 36349555220, 41392043604, 45474132500, 0, 0, 0, 0,
  0, 28357173573, 31834972485, 36349555013, 40391352645, 45474128197, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471765288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43891377513, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2736866665
]⟩

private def group12_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910161490447, group12_pathWords26, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group12_pathWords26.checked 17910161490447 = true from checked_of_cells (cells := group12_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1607, some w1039, some w62, some w6229, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w12791, some w14, some w483, some w12927, some w2809,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, some w4152, none, some w267, none,
  none, none, none, some w12784, some w3970, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w12928, some w503, some w1555, some w2902, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w9180,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group12_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  515953563220, 581592879700, 662249698900, 727586116180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18632816673, 23211909921, 27181750833, 32273687841, 35342668833,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 18564475299, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32273687844, 36349554980, 41398265124, 45474132260, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2842133284, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group12_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910161490583, group12_pathWords27, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords27.checked 17910161490583 = true from checked_of_cells (cells := group12_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12791, some w14, some w483, some w11364, some w2809,
  some w10262, some w141, none, none, some w17, some w51, some w15, some w373, some w4152, some w2756, some w267, some w142,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w9399, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w10333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10028, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group12_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632816673, 23211909921, 27181750833, 31834985505, 35342668833,
  40391365665, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32273687874,
  36349556034, 41398265154, 45507564306, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474128181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843225449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2524459300, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group12_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910161490711, group12_pathWords28, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords28.checked 17910161490711 = true from checked_of_cells (cells := group12_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w11656, some w100, some w15597, some w990, none, some w11, none, none,
  some w26, some w468, some w11655, some w477, some w15596, some w7467, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w5604, none,
  some w5614, none, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6442, some w2385, some w10144, some w2974, some w18567,
  some w79, some w141, none, none, some w17, some w3523, some w2384, some w9229, some w2973, some w18566, some w124, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w10133, some w986, some w7891, some w6474, some w684, some w1276, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, some w15383, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11111, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords29 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946938945, 444690813985, 516849021505, 581592896545, 0,
  728121033265, 0, 0, 251665994770, 298624590610, 379946938690, 444690813970, 516849021250, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664036913, 23746683681, 27256304193, 32303063841, 35812684353,
  40926265905, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27256303938, 32303063826,
  35812684098, 40926265650, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32369881620, 35812684308, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776313703, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117586, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182462239, group12_pathWords29, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords29.checked 17910182462239 = true from checked_of_cells (cells := group12_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w938, some w100, some w939, some w990, none, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6442, some w2385, some w3270, some w902, some w15156,
  some w80, some w141, none, none, some w17, some w3523, some w2384, some w373, some w917, some w2756, some w85, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w19093, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords30 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946939425, 444690813985, 516849021985, 581592896545, 0,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036913, 23746683681, 27256304673, 32369885985, 35812684833,
  40926266145, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27793175874, 32369885970,
  36349556034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793090919, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182462263, group12_pathWords30, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group12_pathWords30.checked 17910182462263 = true from checked_of_cells (cells := group12_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w133, none, some w5891, none, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, some w109,
  some w288, some w1039, some w757, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14865, some w213, some w6442, some w2385, some w5803, some w2974, some w11397,
  some w79, some w41, none, none, some w17, some w3523, some w2384, none, some w2973, none, none, none,
  none, none, none, some w14903, some w319, none, some w297, none, some w16, some w176, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w6946, some w6511, none, none, none, none,
  none, some w146, some w532, some w1819, some w4610, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w29117, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w15378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428
]
private def group12_pathWords31 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361422690865, 0, 516807891505, 0, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 444690797140,
  516849021220, 581592879700, 662249568340, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10074102321, 15729124641, 18664036913, 23746683681, 26379590193, 32303063841, 35771554353,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 0, 0, 0, 0, 0, 17809500579, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 41391913044, 43774277716, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41390598021, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774216551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774216041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612
]⟩

private def group12_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182464151, group12_pathWords31, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords31.checked 17910182464151 = true from checked_of_cells (cells := group12_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w133, some w100, some w5891, some w990, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w757, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6442, some w2385, some w5803, some w2974, some w11397,
  some w13135, some w141, none, none, some w17, some w3523, some w2384, some w373, some w2973, some w2756, none, some w142,
  none, none, none, none, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w4610, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w1468,
  some w35, some w7993, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w14771, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25712
]
private def group12_pathWords32 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361422690865, 444690813985, 516807891505, 581592896545, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249568340, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036913, 23746683681, 26379590193, 32303063841, 35771554353,
  41395189281, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27793175874, 32303063826,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390598021, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2740483617, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844078695
]⟩

private def group12_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182464279, group12_pathWords32, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords32.checked 17910182464279 = true from checked_of_cells (cells := group12_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w11656, none, some w59, none, some w695, some w11, none, none,
  some w26, some w468, some w11655, none, some w422, none, some w6574, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w5604, none,
  some w5614, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w309, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6442, some w2385, some w2806, some w2974, some w188,
  some w79, some w41, none, none, some w17, some w3523, some w2384, some w7318, some w2973, some w607, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w10133, some w986, some w10182, some w6474, none, some w7432, none, none, none, none,
  none, some w239, some w7354, some w2978, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2303, none, none, none, none, none, none, none, some w268,
  some w2393, some w9408, none, none, none, none, none, none, none, none, some w337, some w29853,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, none, none, some w8460, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords33 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946938945, 0, 517983327265, 0, 662338819105,
  728121033265, 0, 0, 251665994770, 298624590610, 379946938690, 0, 517983327250, 0,
  662338819090, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664036913, 23746683681, 26752865313, 32303063841, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 26752865298, 32303063826,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32303063828, 35812684308, 0, 45505458708, 0, 0, 0, 0,
  0, 27793174853, 32369746245, 36349555013, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890405735, 45505319783, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45469537368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 0, 0, 2844091154, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182466079, group12_pathWords33, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords33.checked 17910182466079 = true from checked_of_cells (cells := group12_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w100, some w59, some w990, some w695, some w542, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6442, some w2385, some w2806, some w2974, some w188,
  some w1448, some w141, none, none, some w17, some w3523, some w2384, some w373, some w2973, some w2756, some w3680, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w2550, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w115,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w19260,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w4313, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords34 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 444690813985, 517983327265, 581592896545, 662338819105,
  728120906785, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036913, 23746683681, 26752865313, 32303063841, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27793175874, 32303063826,
  36349556034, 41396176194, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45469475928,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 2023117601,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182466327, group12_pathWords34, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords34.checked 17910182466327 = true from checked_of_cells (cells := group12_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w938, some w10405, some w939, some w107, none, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w1220, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, some w3450, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w17973, some w3385, some w14924, some w2385, some w3270, some w902, some w15156,
  some w80, some w2153, none, none, some w17, some w14923, some w2384, some w18387, some w917, some w246, some w85, some w2173,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w18227, some w406, some w6467, some w3838, some w2679, some w3690, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w18837, some w19269,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17435, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w25629
]
private def group12_pathWords35 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946939425, 453714138145, 516849021985, 591152960545, 0,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727580746840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756567345, 14908019745, 18666124065, 23746683681, 27256304673, 32369885985, 35812684833,
  40926266145, 45505475361, 0, 0, 15729124674, 18666124050, 23746683666, 28357133634, 32369885970,
  36947060034, 40926266130, 45505475346, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23780077860,
  27256303908, 32303063844, 35812684068, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40385979480, 45473801304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1989817377,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842113112
]⟩

private def group12_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182593079, group12_pathWords35, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords35.checked 17910182593079 = true from checked_of_cells (cells := group12_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w133, some w10405, some w5891, some w107, none, some w1802, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w757, some w1220, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, some w3450, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w17973, some w3385, some w14924, some w2385, some w5803, some w2974, some w11397,
  some w418, some w2153, none, none, some w17, some w14923, some w2384, some w18387, some w2973, some w246, none, some w2173,
  none, none, none, none, some w319, none, some w297, none, some w16, some w92, none, none,
  none, none, some w18227, some w406, some w6467, some w3838, some w2679, some w3690, none, none, none, none,
  none, some w3832, some w532, some w3668, some w4610, some w3174, none, none, none, none, none, none,
  some w15067, some w23, some w15343, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w18837, some w19269,
  none, none, none, none, none, none, none, none, none, some w29349, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w24235, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w25196
]
private def group12_pathWords36 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361422690865, 453714138145, 516807891505, 591152960545, 0,
  702102787105, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249568340, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727580746840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756567345, 14908019745, 18666124065, 23746683681, 26379590193, 32303063841, 35771554353,
  41397146657, 45505475361, 0, 0, 15729124674, 18666124050, 23746683666, 28357133634, 32303063826,
  36947060034, 0, 45505475346, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23780077860,
  27256303908, 32303063844, 35812684068, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41390598021, 45473796677, 0, 0, 0,
  0, 0, 0, 31047832614, 36946650198, 41397277734, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40385979480, 45473801304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43881153129, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2238292769, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742428760
]⟩

private def group12_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182595095, group12_pathWords36, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords36.checked 17910182595095 = true from checked_of_cells (cells := group12_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w1853, some w1, some w822, some w11656, some w387, some w15597, some w666, none, some w11, none, none,
  some w26, some w821, some w11655, some w386, some w15596, some w665, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w5604, none,
  some w5614, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, some w5356, none,
  none, none, none, none, none, none, none, some w31288, none, some w6584, none, none,
  none, none, none, none, none, none, some w5355, none, none, none, none, none,
  none, none, none, none, none, some w32519, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w26243, some w3526, some w7326, some w3157, some w15165,
  some w79, some w41, none, none, some w17, some w26244, some w3525, some w4996, some w3156, some w6927, some w124, some w88,
  none, none, none, none, some w26547, none, some w297, none, some w16, some w93, none, none,
  none, none, some w10133, some w986, some w10182, some w6474, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, some w1948, some w19074, none, none, none, none, none, none,
  some w232, some w90, some w15323, some w11570, none, none, none, none, none, none, none, some w27607,
  some w113, some w15383, none, none, none, none, none, none, none, none, some w13126, some w7974,
  none, none, none, none, none, none, none, none, none, some w29155, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords37 : PathTable 10 := ⟨#[
  0, 156637764145, 251665994785, 307180970785, 379946938945, 443548279585, 516849021505, 580985135905, 0,
  728121033265, 0, 0, 251665994770, 307180970770, 379946938690, 443548279570, 516849021250, 580985135890,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265165910, 0, 0, 0, 0,
  0, 0, 0, 0, 573002948935, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265165400, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638004585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 19198810673, 22672941857, 27721767473, 31229322017, 36311570993,
  40926265905, 45507564577, 0, 0, 15729124674, 19198810674, 22672941842, 27721767474, 31229322002,
  36311570994, 40926265650, 45507564562, 0, 0, 0, 0, 23780082195, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32303063828, 35812684308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 41391572837, 43776444773, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390733398, 43789875286, 0, 0,
  0, 0, 0, 0, 0, 35812684103, 41391572327, 43776313703, 0,
  0, 0, 0, 0, 0, 0, 0, 41390732888, 43789874776,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776443753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182724127, group12_pathWords37, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords37.checked 17910182724127 = true from checked_of_cells (cells := group12_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w469, none, none, some w11692, none, some w443, none, none, none,
  some w26, some w468, some w11637, none, some w30985, none, some w527, some w50, none, none, none, none,
  some w11636, none, some w11691, none, none, some w56, none, none, none, none, some w5604, none,
  some w5614, none, some w62, none, none, none, none, none, none, some w31, none, some w846,
  none, some w19949, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6442, some w2385, some w27003, some w2974, some w12966,
  none, some w1204, none, none, none, some w3523, some w2384, some w27002, some w2973, none, some w124, some w88,
  none, none, none, some w26113, none, some w755, some w1817, some w12965, some w123, some w93, none, none,
  none, none, some w10133, some w986, some w10182, some w6474, some w584, some w29865, none, none, none, none,
  none, some w239, some w1402, some w2978, some w15277, some w13237, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w15465,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6056, none,
  none, some w25620, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords38 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298624590625, 0, 0, 515994379585, 0, 662272697665,
  0, 0, 0, 251665994770, 298624590610, 361107122050, 0, 509393061250, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361088117155, 0, 515954272675,
  0, 0, 728121032995, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586058565, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664036913, 23746683681, 28356805953, 32303063841, 34958042433,
  0, 43797407041, 0, 0, 0, 18664036914, 23746683666, 28356724098, 32303063826,
  0, 40926265650, 45507564562, 0, 0, 0, 17490602403, 0, 27180304803,
  32369885475, 34917935523, 40926265635, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32303063828, 35812684308, 41392043604, 45472031508, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 40391291205, 45474128197, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471765288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023117843, 0, 0, 2842001939, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910186656271, group12_pathWords38, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords38.checked 17910186656271 = true from checked_of_cells (cells := group12_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w1604, some w100, some w2308, some w990, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26133, some w2385, some w483, some w2974, some w5823,
  some w1905, some w141, none, none, some w17, some w3523, some w2384, some w373, some w2973, some w2756, none, some w142,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w9399, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w10333, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w4313, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7297
]
private def group12_pathWords39 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 361456114225, 444690813985, 516005730865, 581592896545, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17856633393, 23746683681, 27181750833, 32303063841, 34969393713,
  41395058721, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27793175874, 32303063826,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 45474128181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843225449, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117601,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882855
]⟩

private def group12_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910186656535, group12_pathWords39, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords39.checked 17910186656535 = true from checked_of_cells (cells := group12_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w11656, none, some w646, none, some w38, some w11, none, none,
  some w26, some w468, some w11655, none, some w7460, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w5604, none,
  some w5614, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6442, some w2385, some w10161, some w2974, some w2809,
  some w79, some w283, none, none, some w17, some w3523, some w2384, some w27005, some w2973, some w7362, some w124, some w771,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w10133, some w986, some w10182, some w6474, none, some w29867, none, none, none, none,
  none, some w239, some w7349, some w2978, some w7391, some w10354, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2257,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, none, none, some w25621, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group12_pathWords40 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946938945, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298624590610, 379946938690, 0, 516379005970, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664036913, 23746683681, 28357186593, 32303063841, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18664036914, 23746683666, 28357186578, 32303063826,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32303063828, 35812684308, 0, 45472035348, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 36349555013, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 0, 0, 2842002194, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group12_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910190850591, group12_pathWords40, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords40.checked 17910190850591 = true from checked_of_cells (cells := group12_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, none, some w646, none, some w38, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, some w109,
  some w288, some w1039, none, some w6229, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14865, some w213, some w6442, some w2385, some w10161, some w2974, some w2809,
  some w1727, some w283, none, none, some w17, some w3523, some w2384, none, some w2973, none, some w267, none,
  none, none, none, some w14903, none, none, some w297, none, some w16, some w176, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w1555, some w11606, none, none, none, none,
  none, some w146, some w2497, some w1819, some w2503, some w9400, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w2257,
  none, none, none, none, none, none, none, none, none, some w15378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w2142, none, none, some w11218, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9119, none, none, some w14829,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7832
]
private def group12_pathWords41 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 444690797140,
  516849021220, 581592879700, 0, 727586116180, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10074102321, 15729124641, 18664036913, 23746683681, 28357186593, 32303063841, 35342668833,
  41398265121, 43896951841, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 41398265154, 0, 0, 0, 0, 17809500579, 0, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 41398265124, 45472035108, 0, 0, 0, 0,
  0, 27793174821, 31834968645, 36349554981, 40391348805, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774216041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117857,
  0, 0, 2842002209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985491236, 0, 0, 2842002212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944295
]⟩

private def group12_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910190850711, group12_pathWords41, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group12_pathWords41.checked 17910190850711 = true from checked_of_cells (cells := group12_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6442, some w2385, some w10161, some w2974, some w2809,
  some w10262, some w141, none, none, some w17, some w3523, some w2384, some w373, some w2973, some w2756, some w267, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w4992, some w406, some w1792, some w3838, some w162, some w11606, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w4313, none, none, some w11218, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9119, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords42 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18664036913, 23746683681, 28357186593, 32303063841, 35342668833,
  40391365665, 45507564321, 0, 0, 15729124674, 18664036914, 23746683666, 27793175874, 32303063826,
  36349556034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23746683684,
  27256303908, 32369881380, 35812684068, 40926261540, 45472035108, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117601,
  0, 0, 2842002209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985491236, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910190850839, group12_pathWords42, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords42.checked 17910190850839 = true from checked_of_cells (cells := group12_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, some w3185, some w646, some w2911, some w38, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, some w6549,
  some w288, some w97, none, some w814, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w17996, some w3141, some w18106, some w2385, some w10161, some w2974, some w2809,
  some w13143, some w283, none, none, some w17, some w3523, some w2384, none, some w2973, none, some w267, none,
  none, none, none, some w18105, none, some w4572, some w297, some w5824, some w16, some w2682, none, none,
  none, none, some w4992, some w406, some w6467, some w3838, some w13144, some w11606, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w18565,
  some w170, some w29866, none, none, none, none, none, none, none, none, some w2897, some w2257,
  none, none, none, none, none, none, none, none, none, some w19124, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w2142, none, none, some w11218, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9119, none, none, some w14829,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25622
]
private def group12_pathWords43 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 442991417905, 516379005985, 580430240305, 662372242465,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 453707462740,
  516849021220, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10608876081, 15728994081, 18666123825, 23746683681, 28357186593, 32303063841, 35342668833,
  41398134561, 43896951841, 0, 0, 15729124674, 18664036914, 23746683666, 0, 32303063826,
  0, 41398265154, 0, 0, 0, 0, 18666123795, 0, 27686963619,
  32369885715, 36276890019, 40926265875, 45505475091, 0, 0, 0, 0, 23746683684,
  27256303908, 32303063844, 35812684068, 41398134564, 45472035108, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 35812684071, 40853718375, 45472035111, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896685929, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117857,
  0, 0, 2842002209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985491236, 0, 0, 2842002212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2842002215
]⟩

private def group12_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910190916119, group12_pathWords43, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group12_pathWords43.checked 17910190916119 = true from checked_of_cells (cells := group12_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w11695, some w1039, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w1994, some w319, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w146, some w11371, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, some w14623, none, none,
  none, none, none, none, none, none, some w11106, some w17505, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group12_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517168370260, 581592879700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32323023141, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 2258252068, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816613, 2258252069, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group12_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216018583, group12_pathWords44, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group12_pathWords44.checked 17910216018583 = true from checked_of_cells (cells := group12_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w448, some w902, some w4355,
  some w80, some w1334, none, none, some w17, some w349, some w15, none, some w917, none, some w85, some w1358,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w165, none, none, none, none,
  none, some w671, some w2078, some w4587, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32369742405, 36132033093, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216020535, group12_pathWords45, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords45.checked 17910216020535 = true from checked_of_cells (cells := group12_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w11695, some w1039, none, some w801, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, some w522, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w11371, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w8407, none, none, none,
  none, none, none, none, none, none, some w17467
]
private def group12_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517168370260, 581592879700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32323023141, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 2023108900, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023108901
]⟩

private def group12_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216020631, group12_pathWords46, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords46.checked 17910216020631 = true from checked_of_cells (cells := group12_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1297, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w165, none, none, none, none,
  none, some w671, some w2078, some w4587, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w7786, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32369742405, 36132033093, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 2020188961,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216022551, group12_pathWords47, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords47.checked 17910216022551 = true from checked_of_cells (cells := group12_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w448, some w902, some w4355,
  some w80, some w1334, none, none, some w17, some w349, some w2592, none, some w917, none, some w85, some w1358,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  some w3509, none, none, none, none, none, none, none, none, some w2109, some w7772, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586
]
private def group12_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27793175585, 32369885985, 36349555745,
  40926266145, 45506446113, 0, 0, 15729124674, 18631729938, 22658261778, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 1416209185, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1416209170, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700
]⟩

private def group12_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216024631, group12_pathWords48, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group12_pathWords48.checked 17910216024631 = true from checked_of_cells (cells := group12_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, some w254, none, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w165, none, none, none, none,
  none, some w671, some w2078, some w4587, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w7786, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32369742405, 36132033093, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2020188961,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216028695, group12_pathWords49, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group12_pathWords49.checked 17910216028695 = true from checked_of_cells (cells := group12_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w938, none, some w939, none, none, some w13, none, none,
  none, some w468, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w25778, some w489, some w14922, some w2385, some w3270, some w902, some w15156,
  some w80, some w1334, none, none, some w17, some w14921, some w2384, none, some w917, none, some w85, some w1358,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w18226, some w406, some w3665, some w3838, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w6174, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1499, none, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords50 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946939425, 0, 516849021985, 0, 0,
  728121033505, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756383793, 15729054753, 18663187233, 23746683681, 27256304673, 32369885985, 35812684833,
  40926266145, 45506446113, 0, 0, 15729124674, 18663187218, 23746683666, 0, 32369885970,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23733088548,
  27256303908, 32323023140, 35812684068, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793090409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019902241,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910249570871, group12_pathWords50, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group12_pathWords50.checked 17910249570871 = true from checked_of_cells (cells := group12_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, none, none, none, none, none, some w11, none, none,
  none, some w468, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, some w109,
  some w288, some w1039, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2267, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w14865, some w489, some w14922, some w2385, none, some w2974, none,
  some w79, some w41, none, none, some w17, some w14921, some w2384, none, some w2973, none, none, none,
  none, none, none, some w14903, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w18226, some w406, some w3665, some w3838, none, none, none, none, none, none,
  none, some w146, some w11371, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w5578, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w15378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, some w14623, none, none,
  none, none, none, none, none, none, some w11106, some w17505, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group12_pathWords51 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298624590610, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 444690797140,
  516849021220, 581592879700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10074102321, 15729054753, 18663187233, 23746683681, 0, 32303063841, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18663187218, 23746683666, 0, 32303063826,
  0, 0, 0, 0, 0, 0, 17809500579, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23733088548,
  27256303908, 32323023140, 35812684068, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32323023141, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138471, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774216041, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 2258252068, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816613, 2258252069, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group12_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910249570967, group12_pathWords51, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords51.checked 17910249570967 = true from checked_of_cells (cells := group12_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  none, some w19647, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w13446, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, some w4777, some w4343, some w1421,
  some w79, some w141, none, none, some w436, some w51, some w15, some w3658, some w10179, some w27800, none, some w142,
  none, none, none, some w134, none, some w3528, some w297, some w12993, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, some w588, none, none, none, none, none, none,
  some w479, some w23, none, some w11579, none, none, none, none, none, none, none, some w662,
  some w35, some w15386, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group12_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  0, 581592895780, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700436354680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 27792655665, 31837082657, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 31837066562,
  36349555986, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27792655635,
  32369885715, 36349035795, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43840084086, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group12_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778775, group12_pathWords52, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group12_pathWords52.checked 17910685778775 = true from checked_of_cells (cells := group12_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w3433, none, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w1955, none, none, some w3444,
  none, none, none, none, none, none, none, some w1957, none, some w15713, none, none,
  none, none, none, none, none, none, some w1958, some w13446, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w10179, some w2753, none, some w1132,
  none, none, none, some w134, some w2073, some w3528, some w297, some w12993, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, some w2304, none, none, none, none, none, none,
  some w479, some w3995, none, none, none, none, none, none, none, none, none, some w662,
  some w4815, some w15386, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w5215, none, some w8454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w25062, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group12_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 700436343175, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 700436354680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31837066562,
  36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 21783611811, 27792655635,
  32369885715, 36349035795, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 43777272167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2271548196, 0, 2841973540, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736079463,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group12_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685780567, group12_pathWords53, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group12_pathWords53.checked 17910685780567 = true from checked_of_cells (cells := group12_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1297, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, none, some w297, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5543, some w503, none, some w474, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w4117, none, none, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, none,
  none, none, none, none, none, none, none, some w8415
]
private def group12_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 581592879700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32369885745, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1450742321, 0, 0,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271847205
]⟩

private def group12_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685780631, group12_pathWords54, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group12_pathWords54.checked 17910685780631 = true from checked_of_cells (cells := group12_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w1039, none, some w135, none, none, none, none, none, some w4, some w211, some w68,
  none, some w1680, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, some w13443, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w1297, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w297, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w5543, some w503, none, some w474, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w3069, none, none, none, none, none, none,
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
private def group12_pathWords55 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 581592879700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 700387191175, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32369885745, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32369885715, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43798525509, 0, 0, 0,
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

private def group12_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685786775, group12_pathWords55, 3, [3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group12_pathWords55.checked 17910685786775 = true from checked_of_cells (cells := group12_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, none, some w297, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1643, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w2142, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32369885715, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023117857,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685790743, group12_pathWords56, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords56.checked 17910685790743 = true from checked_of_cells (cells := group12_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w2145, some w5001, some w1586,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w176, none, none,
  none, none, some w3527, some w22, some w5543, some w503, none, some w19121, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w3174, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w13228,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11130, none, some w11219,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14827
]
private def group12_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27181811505, 31047701537, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23245304100,
  27793174820, 31837065812, 36349554980, 0, 43881424164, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471634296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305241380, 0, 2842112292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841977720
]⟩

private def group12_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685909655, group12_pathWords57, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group12_pathWords57.checked 17910685909655 = true from checked_of_cells (cells := group12_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w2145, some w5001, some w4357,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, some w134, some w319, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w582, some w503, some w1239, some w4184, none, none, none, none,
  none, some w3832, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11217
]
private def group12_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27181811505, 31047701537, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 32373941844, 36349554980, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841777016
]⟩

private def group12_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685911575, group12_pathWords58, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group12_pathWords58.checked 17910685911575 = true from checked_of_cells (cells := group12_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w8747, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w6228, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10102, some w9201, some w9214, some w3526, some w9243, some w3157, some w8547,
  some w4372, some w8626, none, none, some w17, some w9213, some w3525, some w9242, some w3156, some w8546, none, some w8625,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w9241, some w532, some w8545, some w896, some w8624, none, none, none, none, none, none,
  some w96, some w12978, some w1708, some w2551, none, none, none, none, none, none, none, some w9306,
  some w35, some w9398, none, none, none, none, none, none, none, none, some w10261, some w13230,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w6869, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17876
]
private def group12_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  701532501025, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727547192440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790121265, 14337733665, 19202986785, 22672941857, 28327564065, 31229322017, 36883944225,
  41395057697, 45473878817, 0, 0, 15729124674, 19202986770, 22672941842, 28327564050, 31229322002,
  36883944210, 0, 45473878802, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28327551285, 31837065797, 36883931445, 41390589797, 45473866037, 0, 0, 0,
  0, 0, 0, 32373941334, 36308624214, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36881764935, 41390589287, 45471699527, 0,
  0, 0, 0, 0, 0, 0, 0, 40352425080, 45471704184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2740352033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837664888
]⟩

private def group12_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910686040855, group12_pathWords59, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords59.checked 17910686040855 = true from checked_of_cells (cells := group12_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w4433, none, none, none, none, none, none, some w5, none, none, some w1254,
  none, none, none, none, none, none, none, some w186, none, some w157, none, none,
  none, none, none, none, none, none, some w429, some w8082, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w3526, some w3149, some w3157, some w15164,
  some w79, some w41, none, none, some w17, some w51, some w3525, some w692, some w3156, some w6927, none, none,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, some w3679, some w11566, none, none, none, none, none, none,
  some w96, some w23, none, some w2082, none, none, none, none, none, none, none, some w2502,
  some w2024, some w10317, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14524, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11189
]
private def group12_pathWords60 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700388575045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22672941857, 27186991665, 31229322017, 36311568945,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 0, 0, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390597957, 43774469957, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831777, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737198200
]⟩

private def group12_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910686042647, group12_pathWords60, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group12_pathWords60.checked 17910686042647 = true from checked_of_cells (cells := group12_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w1802, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w3526, some w10140, some w3157, some w13022,
  some w418, some w13235, none, none, some w17, some w2246, some w3525, some w692, some w3156, some w13021, none, some w13234,
  none, none, none, some w134, some w2970, some w1311, some w297, some w8529, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, some w2083, none, none, none, none,
  none, some w3832, some w532, some w3668, some w896, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w3542, some w4829,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group12_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 22672941857, 27186669857, 31229322017, 36881855265,
  41397146657, 45471789857, 0, 0, 15729124674, 18632700690, 22672941842, 27186993714, 31229322002,
  36881855250, 0, 45471789842, 0, 0, 0, 18630611475, 23245308435, 27186991635,
  32369885715, 36311568915, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 45400421972, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41390589797, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group12_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910686171671, group12_pathWords61, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group12_pathWords61.checked 17910686171671 = true from checked_of_cells (cells := group12_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19380, none, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, some w15595, none, some w1396, none, none, none, none, some w1490,
  some w15523, none, some w15592, none, none, some w0, none, none, none, none, some w7, none,
  some w15591, none, some w598, some w2368, none, none, none, none, none, some w4, none, some w68,
  none, some w15760, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4570, some w1297, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w18542, none, some w2026,
  none, none, none, some w134, some w26381, some w2167, some w297, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w18462, some w503, some w3997, some w19270, none, none, none, none,
  none, some w87, some w532, some w1188, some w18838, some w15469, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w19266,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w25631,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375557505, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 515725944130, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 361339775395, 0, 515702614435,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515701904980, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727585993285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  34689606978, 0, 43780629826, 0, 0, 0, 18630611475, 22591993875, 27181287843,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32232347220, 36349554980, 39243511380, 45474124580, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40391225925, 45474124357, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471769368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2842132772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910687875607, group12_pathWords62, 3, [3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group12_pathWords62.checked 17910687875607 = true from checked_of_cells (cells := group12_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group12_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1607, some w1039, some w62, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w483, some w1297, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w3970, none, some w297, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5543, some w503, some w584, some w326, none, none, none, none,
  none, some w146, some w532, some w1819, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group12_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  515953563220, 581592879700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181750833, 32369885745, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22591007139, 0,
  32369885715, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group12_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910689972887, group12_pathWords63, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group12_pathWords63.checked 17910689972887 = true from checked_of_cells (cells := group12_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch60 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group12_seed0, group12_seed1, group12_seed2, group12_seed3, group12_seed4, group12_seed5, group12_seed6, group12_seed7, group12_seed8, group12_seed9, group12_seed10, group12_seed11, group12_seed12, group12_seed13, group12_seed14, group12_seed15, group12_seed16, group12_seed17, group12_seed18, group12_seed19, group12_seed20, group12_seed21, group12_seed22, group12_seed23, group12_seed24, group12_seed25, group12_seed26, group12_seed27, group12_seed28, group12_seed29, group12_seed30, group12_seed31, group12_seed32, group12_seed33, group12_seed34, group12_seed35, group12_seed36, group12_seed37, group12_seed38, group12_seed39, group12_seed40, group12_seed41, group12_seed42, group12_seed43, group12_seed44, group12_seed45, group12_seed46, group12_seed47, group12_seed48, group12_seed49, group12_seed50, group12_seed51, group12_seed52, group12_seed53, group12_seed54, group12_seed55, group12_seed56, group12_seed57, group12_seed58, group12_seed59, group12_seed60, group12_seed61, group12_seed62, group12_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
