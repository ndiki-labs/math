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
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w2145, some w820, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group1_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27181811505, 31763634737, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group1_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096040599, group1_pathWords0, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords0.checked 17902096040599 = true from checked_of_cells (cells := group1_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, none, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w135, none, none, none, none, none, some w4, some w211, some w1176,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w2330, some w277, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2083, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12520, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group1_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22657143315, 27181681059,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731891781, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group1_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096048663, group1_pathWords1, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords1.checked 17902096048663 = true from checked_of_cells (cells := group1_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w13363, none, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w3732, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26075, some w291, some w202, some w3149, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w1694, none,
  none, none, none, some w134, some w1741, some w1311, none, some w27912, some w16, some w29745, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w5263, some w6155, some w1241, none, none, none, none, none, none,
  some w96, some w28073, some w1200, some w1390, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, some w149, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14539, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group1_pathWords2 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 580150437460, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722763377, 18630611505, 22675039009, 27186991665, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27186991635,
  0, 36815849235, 40926265875, 45405783827, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946670630, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 1737073441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699186979, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group1_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096140823, group1_pathWords2, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group1_pathWords2.checked 17902096140823 = true from checked_of_cells (cells := group1_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w127,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w246, none, none,
  none, none, none, some w134, some w11296, some w1311, none, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w2294, none, some w2083, none, none, none, none,
  none, some w87, some w21, some w13009, some w4803, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12491, none, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group1_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 23160459795, 27186991635,
  0, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810487365, 40922850405, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447528737, 0, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group1_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096245271, group1_pathWords3, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords3.checked 17902096245271 = true from checked_of_cells (cells := group1_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4857, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3732, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w2117, some w202, some w10140, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, some w1694, none,
  none, none, none, some w134, some w1741, some w1311, none, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w87, some w21, some w6139, some w896, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w5778, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w11194, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group1_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630289697, 22675039009, 27186669857, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630611475, 22583675299, 27186991635,
  0, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309190689, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2742101078, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group1_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096269847, group1_pathWords4, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords4.checked 17902096269847 = true from checked_of_cells (cells := group1_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w418, some w141, none, none, some w17, some w273, some w15, some w303, none, some w246, none, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w1485,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9967,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17874
]
private def group1_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  41397146657, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161267489, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837526358
]⟩

private def group1_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096499479, group1_pathWords5, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords5.checked 17902096499479 = true from checked_of_cells (cells := group1_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, some w107, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w135, none, none, none, none, none, some w4, some w211, some w2913,
  none, some w1680, none, none, none, none, none, none, some w5, some w185, none, some w15712,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, some w14, some w302, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w432, some w22, none, none, none, some w2083, none, none, none, none,
  none, some w87, none, none, none, some w189, none, none, none, none, none, none,
  none, none, none, some w1487, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17274,
  some w3806, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, some w642,
  none, none, none, none, none, some w12520, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group1_pathWords6 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700391650630, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 0, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1180141857, 1468637985, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1731891781, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group1_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096507415, group1_pathWords6, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords6.checked 17902096507415 = true from checked_of_cells (cells := group1_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w281, some w9321,
  some w4372, some w1335, none, none, some w17, some w273, some w203, some w303, none, some w2340, none, some w1348,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w1675, none, none, none, none, none, none,
  some w96, some w12978, some w1708, some w2551, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w11596,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8440
]
private def group1_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 32373953569, 36946932769,
  41395057697, 45507433249, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36308624214, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735884118
]⟩

private def group1_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096630551, group1_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords7.checked 17902096630551 = true from checked_of_cells (cells := group1_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w15522, some w845, some w422, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w13343, some w10421, some w598, some w3204, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  none, none, none, none, some w12767, some w11266, some w15, some w1618, some w1312, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, some w2746, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, some w4002, some w546, none, none, none, none,
  none, some w992, some w86, some w13010, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w9302,
  some w113, some w9394, none, none, none, none, none, none, none, none, some w10257, some w15444,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14574, some w12588, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17487, none, some w11222, none, none, none, none, none, none,
  none, none, none, some w25492
]
private def group1_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361187654290, 434890119730, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515708171860, 580132681300, 662265427540, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 0, 0, 0, 14583691410, 18626549778, 23211909906, 27180702258, 31763544722,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 40920823380, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812779845, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 41391572327, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 45402706968,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1983551506, 2309187346, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2166989671, 0, 2843812711,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837669656
]⟩

private def group1_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097977871, group1_pathWords8, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group1_pathWords8.checked 17902097977871 = true from checked_of_cells (cells := group1_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w627, some w1472, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w291, some w14, some w448, some w1644, some w2754,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w1619, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w8507, some w10214, some w1554, some w2175, none, none, none, none,
  none, some w146, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, some w11523, some w1356, none, none, none, none, none, none, none, some w200,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group1_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 508219267105, 581519517985, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18630611505, 23211909921, 27793175585, 32373949729, 36344863281,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 31763704194,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31761930804, 36344863284, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41393924214, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group1_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038327, group1_pathWords9, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords9.checked 17902100038327 = true from checked_of_cells (cells := group1_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w1421,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2077, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w3414, none, none, none, none, none, none, none, some w200,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group1_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group1_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038551, group1_pathWords10, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords10.checked 17902100038551 = true from checked_of_cells (cells := group1_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1472, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1501, some w14, some w448, some w2672, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1387, some w2977, some w85, some w204,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w1196, none, none, none, none,
  none, some w87, some w21, some w11407, some w1182, some w2128, none, none, none, none, none, none,
  some w96, some w23, none, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24830, some w427, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group1_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581519517985, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162939425, 23211909921, 27793175585, 31763704097, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342178629, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121192,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group1_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100040247, group1_pathWords11, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group1_pathWords11.checked 17902100040247 = true from checked_of_cells (cells := group1_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w1472, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1519, some w14, some w448, some w2672, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11166, some w2961, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group1_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519517985, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18626549793, 23211909921, 27793175585, 31763704097, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587251752,
  2837526136, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group1_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100042295, group1_pathWords12, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group1_pathWords12.checked 17902100042295 = true from checked_of_cells (cells := group1_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, none, some w248, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1643, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11057,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w12675
]
private def group1_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1178245153, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2741469765
]⟩

private def group1_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100050455, group1_pathWords13, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords13.checked 17902100050455 = true from checked_of_cells (cells := group1_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1370, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w13363, some w6215, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, none, none, none, none, none, none, none, some w5, some w3564, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, some w3732, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, some w483, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, some w1694, none,
  none, none, none, some w134, some w2209, some w5532, some w248, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w6187, none, none, none, none,
  none, some w87, some w21, some w5263, some w6155, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12564, some w14708, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24796, some w427, none, none, none, none, none, none, none, none,
  none, some w12653
]
private def group1_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434902833265, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 580150437460, 662254921300, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 27181750833, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 23204104611, 27181811475,
  31763630499, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45507225172, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41390924357, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2266212644, 2586932772, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586932776,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736218761
]⟩

private def group1_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100072983, group1_pathWords14, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords14.checked 17902100072983 = true from checked_of_cells (cells := group1_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w627, some w721, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w2672, some w11432,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1619, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1175, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10024, some w17795, none, none, none, none, none, none, none, none,
  none, some w17796
]
private def group1_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 508219267105, 591149754145, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763704097, 36816966705,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 31763704194,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921805910, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2739234600, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234601
]⟩

private def group1_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100103735, group1_pathWords15, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group1_pathWords15.checked 17902100103735 = true from checked_of_cells (cells := group1_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w143, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w135, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w134, some w2330, some w277, some w248, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4306, none, some w17411, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group1_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 27181681059,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416071457, 0, 1984076337,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group1_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100111895, group1_pathWords16, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group1_pathWords16.checked 17902100111895 = true from checked_of_cells (cells := group1_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w2117, some w14, some w448, some w2672, some w4357,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w1619, some w246, some w85, some w204,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10024, some w7286, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group1_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630289697, 23211909921, 27793175585, 31763704097, 36813760305,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2742441000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group1_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100169271, group1_pathWords17, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group1_pathWords17.checked 17902100169271 = true from checked_of_cells (cells := group1_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, some w211, none,
  some w1101, some w6595, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w2145, some w820, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w2330, none, some w248, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w87, some w21, some w13009, some w9337, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4306, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group1_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181811505, 31763634737, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36810487365, 40837019205, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group1_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100177431, group1_pathWords18, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords18.checked 17902100177431 = true from checked_of_cells (cells := group1_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8671, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w4857, some w2132, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, some w3732, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, some w1694, none,
  none, none, none, some w134, some w2209, some w5532, some w248, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w6139, some w5570, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w3413,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w11194, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7286
]
private def group1_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434908013425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 662254920790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41390925122, 0, 0, 0, 0, 18630611475, 23204104611, 27181811475,
  31763630499, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41390932549, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2742101078, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742441000
]⟩

private def group1_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100202007, group1_pathWords19, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group1_pathWords19.checked 17902100202007 = true from checked_of_cells (cells := group1_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w143, some w148, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, some w211, some w127,
  some w1101, some w1680, none, none, none, none, none, none, some w5, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w820, some w7906,
  some w79, some w41, none, none, some w17, some w359, some w203, some w2386, none, none, none, none,
  none, none, none, some w134, some w11296, some w1311, some w248, some w324, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w7404, some w13169, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12491, none, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group1_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31763634737, 36343814705,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23160459795, 27186991635,
  31763630499, 36344965539, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390606150, 43774478150, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447528737, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group1_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100308503, group1_pathWords20, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords20.checked 17902100308503 = true from checked_of_cells (cells := group1_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, some w745, none, none, none, none, none, some w1369,
  none, some w6543, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w3564, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, some w3732, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w202, some w3149, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, some w1694, none,
  none, none, none, some w134, some w10126, some w1311, some w248, some w4594, some w16, some w4827, none, none,
  none, none, some w73, some w22, none, some w2980, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w5263, some w5570, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w612, some w12657, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24795, some w427, none, none, none, none, none, none, none, none,
  none, some w17775
]
private def group1_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 0, 434984094115, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 700472181400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 22675039009, 27186991665, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22667233699, 27186991635,
  31763630499, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36812453460, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36259402309, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2586911830, 2736878678, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586932264,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736210569
]⟩

private def group1_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100333079, group1_pathWords21, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords21.checked 17902100333079 = true from checked_of_cells (cells := group1_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, none, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w17403, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, some w2143, none, none, none, none, none, none,
  none, none, none, some w14664
]
private def group1_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390606166, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1967299121,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165655
]⟩

private def group1_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100562583, group1_pathWords22, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group1_pathWords22.checked 17902100562583 = true from checked_of_cells (cells := group1_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1421,
  some w1905, some w141, none, none, some w17, some w273, some w15, some w303, none, none, none, some w142,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w355, some w1485,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w17402, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, some w1140, none, none, none, none, none, none,
  none, none, none, some w5216
]
private def group1_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1966774305,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170263
]⟩

private def group1_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100562711, group1_pathWords23, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group1_pathWords23.checked 17902100562711 = true from checked_of_cells (cells := group1_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, some w143, some w148, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w135, none, none, none, none, none, some w4, some w211, some w2913,
  some w1101, some w1680, none, none, none, none, none, none, some w5, some w185, some w9484, some w15712,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, none, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w18124, some w2330, some w18258, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, some w13132, some w11564, none, none, none, none, none, none, none, some w286,
  some w6497, none, none, none, none, none, none, none, none, none, some w355, some w6169,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w4974
]
private def group1_pathWords24 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403445, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249698630, 700391650630, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18882269715, 22657143315, 26935333395,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41392043334, 43774408006, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774141816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165638
]⟩

private def group1_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100570647, group1_pathWords24, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords24.checked 17902100570647 = true from checked_of_cells (cells := group1_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9164
]
private def group1_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742559830
]⟩

private def group1_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100693527, group1_pathWords25, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group1_pathWords25.checked 17902100693527 = true from checked_of_cells (cells := group1_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w148, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w260, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w203, some w303, none, none, none, none,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, some w149, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12662
]
private def group1_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 1737073441, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737337430
]⟩

private def group1_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100824599, group1_pathWords26, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group1_pathWords26.checked 17902100824599 = true from checked_of_cells (cells := group1_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2555, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w598, some w2368, none, none, none, none, none, some w4, none, none,
  some w9485, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4570, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w9353, some w13238, none, none, none, none,
  none, some w87, some w21, none, some w1057, some w10320, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23529, none, none, some w14580, none,
  none, some w2115, none, none, none, none, none, none, some w515, none, none, some w12654,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12720
]
private def group1_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508217764225, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662255919685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181427073, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390994980, 45501064788, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 43780629061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164089363, 0,
  0, 1985227171, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2736289316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843816551
]⟩

private def group1_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902097943063, group1_pathWords27, 3, [2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group1_pathWords27.checked 17902097943063 = true from checked_of_cells (cells := group1_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, some w845, some w1111, some w453, some w527, some w50, none, none, none, some w1490,
  none, some w11662, some w15577, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, some w311, some w32120, some w2134, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w2618,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w1618, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w3058, some w2746, some w4780, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w3549, none, none, none, none,
  none, some w992, some w86, some w958, some w4177, some w5583, none, none, none, none, none, none,
  some w1022, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w9993, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5775, none, some w1165, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group1_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 298089261475, 0, 434890090915, 508217010595,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662272308820, 728033752660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180702258, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27180632355,
  31763564835, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41392042309, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985222802, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839382, 0, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group1_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902102168079, group1_pathWords28, 3, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords28.checked 17902102168079 = true from checked_of_cells (cells := group1_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w148, some w1561, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w19794, some w8756, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w483, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w11609, none, none, none, none,
  none, some w87, some w21, some w284, some w7954, some w13239, none, none, none, none, none, none,
  some w96, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w14579, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9123, none, some w612, none, none, none, none, none,
  none, none, none, none, some w5217
]
private def group1_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 581519448625, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662255597140, 728017040980, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181750833, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45501019732, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390993989, 45501065061, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985227137,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2014520406, 0, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩

private def group1_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902102200855, group1_pathWords29, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords29.checked 17902102200855 = true from checked_of_cells (cells := group1_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1472, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w213, some w291, some w14, some w448, some w1644, some w2754,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1763, none, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w10214, some w1555, some w2175, none, none, none, none,
  none, some w146, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w7833, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5500, some w1581, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group1_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581519517985, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 15729124641, 18630611505, 23211909921, 27793175585, 32373949729, 36344863281,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 0,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36344863284, 41398265124, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2843952417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586990200,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group1_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232631, group1_pathWords30, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group1_pathWords30.checked 17902104232631 = true from checked_of_cells (cells := group1_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w529, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w600, none, some w453, some w354, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w6985,
  none, some w3434, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11769,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w4576, some w1572, some w2754,
  some w1727, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w2753, some w2817, some w771,
  none, none, none, some w134, none, some w3976, some w3531, some w2499, some w123, some w176, none, none,
  none, none, some w787, some w82, some w12906, none, some w1116, some w3294, none, none, none, none,
  none, some w400, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w479, some w90, some w11465, some w679, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12595, some w14806, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group1_pathWords31 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  0, 581517812500, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726474504310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175121, 32373941569, 36344863281,
  41398265121, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36344773266, 41398265106, 43896951826, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540355, 36344768931, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761990420, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 39279736950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452706936,
  2837791032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group1_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232655, group1_pathWords31, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group1_pathWords31.checked 17902104232655 = true from checked_of_cells (cells := group1_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w477, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11767,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, some w691, some w291, some w14, some w3153, none, some w1421,
  some w2893, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w2753, some w2817, some w142,
  none, none, none, some w134, none, some w3152, some w3531, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w11355, none, some w684, some w1276, none, none, none, none,
  none, some w400, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w479, some w90, some w13069, some w679, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3514, some w1615, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12595, some w12702, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group1_pathWords32 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726407657590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  39250781505, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36344773266, 41398265106, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540355, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31762977300, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 39212890230, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309182482, 2557891346, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452706936,
  2837529912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group1_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232783, group1_pathWords32, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group1_pathWords32.checked 17902104232783 = true from checked_of_cells (cells := group1_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  none, some w3433, some w3884, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w15742,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, none, some w291, some w14, some w4777, some w281, some w1421,
  some w79, some w141, none, none, some w436, some w51, some w15, some w3658, some w1413, some w2753, some w2817, some w142,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w11386, some w1996, some w162, some w4178, none, none, none, none,
  none, some w400, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w479, some w23, some w15258, some w192, none, none, none, none, none, none, none, some w662,
  some w170, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2431, some w25690,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group1_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  0, 581516372260, 662372241700, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726458775670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 0, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373937474,
  36344773266, 41398265106, 45507564306, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373952804, 36344932644, 40926261540, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 39264008310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853718375, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2843955492, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group1_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232791, group1_pathWords33, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords33.checked 17902104232791 = true from checked_of_cells (cells := group1_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w529, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w600, none, some w453, some w354, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w3434, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w11769,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1572, some w2754,
  some w1727, some w1037, none, none, some w950, some w51, some w15, none, some w1270, none, some w124, some w771,
  none, none, none, some w134, none, some w3976, some w3531, none, some w123, some w176, none, none,
  none, none, some w787, some w82, some w12906, none, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w90, some w11465, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group1_pathWords34 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726474504310, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373941569, 36344863281,
  41398265121, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540355, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 31761990420, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 39279736950, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group1_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104232591, group1_pathWords34, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group1_pathWords34.checked 17902104232591 = true from checked_of_cells (cells := group1_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, some w477, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w11768, none, none, none, none, none, none, some w34, none, none, some w11767,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w9502, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  some w2893, some w141, none, none, some w11252, some w1540, some w15, none, some w851, none, some w124, some w142,
  none, none, none, some w134, some w2666, some w3152, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w11355, some w1109, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, some w9286, some w11464, some w4186, none, none, none, none, none, none,
  some w9268, some w90, some w13069, some w679, none, none, none, none, none, none, none, some w9301,
  some w657, some w9392, none, none, none, none, none, none, none, none, some w9334, some w1485,
  none, none, none, none, none, none, none, none, none, some w6519, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w4971, none, some w17877,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w6431, none, none, none, none, none, none,
  none, none, none, some w12702
]
private def group1_pathWords35 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 444690813970, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726445547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726407657590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726442186360, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  39250781505, 45507564321, 0, 0, 14295660690, 17556871730, 23211909906, 0, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 22572140835, 27792643155,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31762977300, 36946712148, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36340668981, 39250780485, 45507547701, 0, 0, 0,
  0, 0, 0, 32365564950, 36946711638, 39212890230, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812702055, 40854701415, 45402636647, 0,
  0, 0, 0, 0, 0, 0, 0, 39247419000, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843151753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2271556116, 0, 2837665300, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837529912
]⟩

private def group1_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104233743, group1_pathWords35, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords35.checked 17902104233743 = true from checked_of_cells (cells := group1_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1472, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w1501, some w14, some w448, some w11360, some w1286,
  some w80, some w283, none, none, some w17, some w51, some w15, none, some w1387, some w2977, some w85, some w204,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1849, some w1196, none, none, none, none,
  none, some w87, some w21, some w11407, some w1577, some w2128, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w25506, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group1_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581519517985, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18162939425, 23211909921, 27793175585, 31763695905, 36946859553,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373949794,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 39212054100, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36342178629, 41398264389, 45507552069, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2837861432, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group1_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104234551, group1_pathWords36, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group1_pathWords36.checked 17902104234551 = true from checked_of_cells (cells := group1_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w148, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w3433, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w1955, none, none, some w15742,
  none, none, none, none, none, none, none, some w1957, none, some w10476, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, none, some w291, some w14, none, some w2334, none,
  some w79, some w283, none, none, some w436, some w51, some w15, none, some w1413, some w2753, some w2817, some w1132,
  none, none, none, some w134, some w2073, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w18424, some w4163, some w1225, some w4178, none, none, none, none,
  none, some w400, some w21, some w15172, some w7408, some w2304, none, none, none, none, none, none,
  some w479, some w3995, some w15258, some w10356, none, none, none, none, none, none, none, some w662,
  some w10265, some w3175, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w6878, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group1_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 581516372260, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 726458775670, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 728048681575, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 0, 18630611505, 23211909921, 0, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32373937474,
  36344773266, 41398265106, 45507563826, 0, 0, 0, 18630611475, 21783611811, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 31760550180, 36946662948, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36342178581, 41398264341, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 39264008310, 45503042598, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40853914215, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group1_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104234583, group1_pathWords37, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords37.checked 17902104234583 = true from checked_of_cells (cells := group1_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w148, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w4345, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w254, some w607, some w124, some w88,
  none, none, none, some w134, some w6449, none, some w2889, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w1872, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w9376, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w19214,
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
private def group1_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373957954,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 0,
  32365430115, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36343288389, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45403420280,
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

private def group1_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095847967, group1_pathWords38, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords38.checked 17902095847967 = true from checked_of_cells (cells := group1_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w1472, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w11360, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, none, some w254, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, some w1849, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10024, some w11211, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group1_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519517985, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763695905, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2837730872, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group1_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104236599, group1_pathWords39, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group1_pathWords39.checked 17902104236599 = true from checked_of_cells (cells := group1_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w477, some w422, some w453, some w354, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w11767,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w11766, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  some w2893, some w141, none, none, some w950, some w51, some w15, none, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w3152, some w2889, none, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w11355, some w2676, some w684, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w10186, some w90, some w13069, some w679, none, none, none, none, none, none, none, some w11430,
  some w657, some w11597, none, none, none, none, none, none, none, none, some w11463, some w10342,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7791, some w1615, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12594, some w12702, none, none, none, none, none, none, none, none,
  none, some w11193
]
private def group1_pathWords40 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519358610,
  662372242450, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726407657590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407657080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  39250781505, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27792643155,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31762977300, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365430070, 36946711638, 39212890230, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36810543975, 40854701415, 45400478567, 0,
  0, 0, 0, 0, 0, 0, 0, 39212889720, 45400479288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271433746, 2557891346, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806328,
  2837529912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322025
]⟩

private def group1_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104236815, group1_pathWords40, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group1_pathWords40.checked 17902104236815 = true from checked_of_cells (cells := group1_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, none, some w422, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w907, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  some w2893, none, none, none, some w950, some w1540, some w15, none, some w4581, some w607, some w124, some w3072,
  none, none, none, some w134, some w2666, none, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w2676, some w1849, some w546, none, none, none, none,
  none, some w992, some w86, none, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w10342,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  some w8403, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, none, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6431
]
private def group1_pathWords41 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 0, 517983327250, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  39250781505, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544210,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 18630611475, 22572140835, 0,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36343288340, 39212054100, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400479288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  2016826386, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 0, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843943271
]⟩

private def group1_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104237583, group1_pathWords41, 3, [1, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords41.checked 17902104237583 = true from checked_of_cells (cells := group1_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w845, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w311, none, some w19922, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10107, some w691, some w291, some w14, none, none, none,
  some w2893, some w19213, none, none, some w436, some w5797, some w15, some w5530, some w4581, some w2753, some w2817, some w771,
  none, none, none, some w134, none, some w2746, some w3531, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, some w2980, some w18800, some w29727, none, none, none, none,
  none, some w400, some w86, some w958, none, some w9395, none, none, none, none, none, none,
  some w479, some w90, some w9335, some w29728, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w9388, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, some w6871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12595, some w3962, none, none, none, none, none, none, none, none,
  none, some w3961
]
private def group1_pathWords42 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434890119730, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 591147398740, 0, 726445548820, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177326161, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 45402846801, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 31763544210,
  36344773266, 41398265106, 43896951826, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540355, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 36812453460, 39250781460, 45402845524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 0, 45402845509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 39250760790, 45402845526, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951081, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 2743559442, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2452706936,
  2736871032, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736088969
]⟩

private def group1_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104265295, group1_pathWords42, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group1_pathWords42.checked 17902104265295 = true from checked_of_cells (cells := group1_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w477, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  some w2893, some w141, none, none, some w950, some w4563, some w15, some w4569, some w851, some w4796, some w124, some w142,
  none, none, none, some w134, none, some w2746, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w11355, some w11431, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, some w958, none, some w9395, none, none, none, none, none, none,
  some w1022, some w7901, some w9335, some w5877, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w29715,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3514, some w1615, some w4978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24529, some w12702, none, none, none, none, none, none, none, none,
  none, some w25166
]
private def group1_pathWords43 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  39250781505, 45507564321, 0, 0, 13226113170, 18583488274, 23211909906, 27173422866, 32373953554,
  36946929426, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27180632355,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31762977300, 36812711700, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 0, 45402845509, 0, 0, 0,
  0, 0, 0, 32365548630, 36258292566, 39250760790, 45507224406, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400679736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309182482, 2557891346, 2843956242, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2451006776,
  2837529912, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740351273
]⟩

private def group1_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104265487, group1_pathWords43, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group1_pathWords43.checked 17902104265487 = true from checked_of_cells (cells := group1_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, some w845, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, none, some w19921, none, none, none, none, none, some w31, none, none,
  none, some w11768, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w2893, none, none, none, some w950, some w1540, some w15, none, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w2666, some w2746, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w18799, some w13216, none, none, none, none,
  none, some w992, some w86, some w958, some w11464, some w9395, none, none, none, none, none, none,
  some w1022, some w90, some w9335, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w17542, none, some w25494,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527, none, some w6431, none, none, none, none, none, none,
  none, none, none, some w4555
]
private def group1_pathWords44 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 0, 726445528660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726445547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 39250761300, 45402846740, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 39250780485, 45402845509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39250760790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2300778068, 0, 2837677844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511, 0, 2843943271,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837649016
]⟩

private def group1_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104266255, group1_pathWords44, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords44.checked 17902104266255 = true from checked_of_cells (cells := group1_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w845, some w422, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w10421, none, some w3204, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w9503, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  some w2893, none, none, none, some w12767, some w51, some w15, none, some w4581, some w607, some w124, some w3072,
  none, none, none, some w134, some w2882, some w2746, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, some w4002, some w546, none, none, none, none,
  none, some w992, some w86, some w13010, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, some w9335, some w679, none, none, none, none, none, none, none, some w9302,
  some w657, some w9394, none, none, none, none, none, none, none, none, some w10257, some w10342,
  none, none, none, none, none, none, none, none, none, some w6520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12588, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12594, some w25477, none, none, none, none, none, none, none, none,
  none, some w11193
]
private def group1_pathWords45 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434890119730, 517983327250, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 580132681300, 0, 728115590740, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726443311480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  39250781505, 0, 0, 0, 14583691410, 18630613554, 23211909906, 0, 31763544210,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 18630611475, 22568077155, 27180632355,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 40920823380, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36812779845, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39250760790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812772375, 40854701415, 45402706967, 0,
  0, 0, 0, 0, 0, 0, 0, 39248544120, 45400479288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861153673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2309187346, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806328,
  2837542456, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322025
]⟩

private def group1_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104269327, group1_pathWords45, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group1_pathWords45.checked 17902104269327 = true from checked_of_cells (cells := group1_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w11360, some w11432,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w29749,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24541, some w427, none, none, none, none, none, none, none, none,
  none, some w17796
]
private def group1_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 31763695905, 36816966705,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45406901304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2457228344,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234601
]⟩

private def group1_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104298039, group1_pathWords46, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group1_pathWords46.checked 17902104298039 = true from checked_of_cells (cells := group1_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w5519, some w14, some w448, some w11360, some w4357,
  some w80, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w85, some w204,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w1849, some w2083, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17604, some w427, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group1_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630281505, 23211909921, 27793175585, 31763695905, 36813760305,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 39212054100, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2454021944,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group1_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104363575, group1_pathWords47, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group1_pathWords47.checked 17902104363575 = true from checked_of_cells (cells := group1_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w148, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, none, none, some w6226,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w3149, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w203, some w692, none, none, some w267, none,
  none, none, none, some w134, some w3056, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1849, some w2220, none, none, none, none,
  none, some w87, some w21, some w4358, some w1577, some w29947, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12486, some w1703, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group1_pathWords48 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27186991665, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 39212054100, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946732869, 41398264389, 45503113029, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417187889, 1699185441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group1_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104496663, group1_pathWords48, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords48.checked 17902104496663 = true from checked_of_cells (cells := group1_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w15629, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w453, none, some w207, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w15740, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w14873, some w14883, some w291, some w202, some w3149, some w15068, none,
  some w1646, some w8641, none, none, some w950, some w51, some w203, some w5529, some w1312, some w607, some w1621, some w88,
  none, none, none, some w134, some w2882, some w1311, some w2889, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w2676, none, some w546, none, none, none, none,
  none, some w992, some w86, some w18662, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w18587, none, some w10366, none, none, none, none, none, none, none, some w15206,
  some w113, some w15442, none, none, none, none, none, none, none, none, some w15256, some w15445,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23966, some w17509, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17573, none, some w25490, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group1_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 580984744225, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 581519358610,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726406681720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147695665, 14584088865, 18630611505, 22675039009, 27186991665, 31228930337, 0,
  40924177185, 45507434033, 0, 0, 13226113170, 18630613554, 22675038994, 26752873490, 31763544722,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 18630611475, 22568077155, 27186991635,
  32365430115, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36343288340, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36810483525, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36307114550, 0, 45507416630, 0, 0,
  0, 0, 0, 0, 0, 36810483015, 41391572327, 45400417607, 0,
  0, 0, 0, 0, 0, 0, 0, 39211914360, 45402707064,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1951808146, 2269471506, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169479, 0, 2837669191,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group1_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096110095, group1_pathWords49, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group1_pathWords49.checked 17902096110095 = true from checked_of_cells (cells := group1_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, some w84, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w83, none, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w2622, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, some w3001, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w202, some w3149, none, none,
  some w2893, none, none, none, some w950, some w51, some w203, some w692, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w18200, some w1311, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w3999, some w4014, none, none, none, none,
  none, some w992, some w86, some w4164, some w7393, some w9395, none, none, none, none, none, none,
  some w1022, some w90, some w9335, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, some w6405, none, some w1738, none, none, none, none,
  none, none, none, some w17573, none, some w25687, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group1_pathWords50 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 434991899425, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 591147398230, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22675039009, 27186991665, 0, 0,
  39250781505, 0, 0, 0, 13226113170, 18630613554, 22675038994, 27186993714, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 23207160195, 27186991635,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 40854713940, 45402388052, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712389, 40854701925, 45402845509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39250760790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 2309169479, 0, 2843943239,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group1_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104527375, group1_pathWords50, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords50.checked 17902104527375 = true from checked_of_cells (cells := group1_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1421,
  some w2343, some w141, none, none, some w17, some w273, some w15, some w303, none, none, some w267, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group1_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36344932641,
  41398260769, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group1_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104757015, group1_pathWords51, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords51.checked 17902104757015 = true from checked_of_cells (cells := group1_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w148, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w1560, none, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w2334, some w4590,
  some w2343, some w283, none, none, some w17, some w273, some w203, some w303, none, none, some w267, none,
  none, none, none, some w134, none, some w1311, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w7425, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w2801, none, none, none, some w17878,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group1_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31763634225, 36327037489,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27186991635,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45400426309, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1702375716, 0, 0, 0, 2837677908, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group1_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902105018903, group1_pathWords52, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords52.checked 17902105018903 = true from checked_of_cells (cells := group1_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w15578, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w1490,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w32183, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w7492, none,
  none, none, none, none, none, none, none, some w6, some w15695, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3007, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w18271, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, some w2026,
  none, none, none, some w134, some w3058, some w2167, some w4783, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w1766, some w29357, none, none, none, none,
  none, some w87, some w21, some w284, some w7954, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w18980, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w29356, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w24021, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, none, none, none, none, none,
  none, none, none, none, some w5217
]
private def group1_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218155905, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089261475, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662365697620, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662255903830, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662365685095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700490077225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181818753, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 43780629826, 0, 0, 0, 18630611475, 23211354531, 27181287843,
  31763634195, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40853730900, 43890406996, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390993989, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41397855318, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 43890394471, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985225601,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩

private def group1_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902106395159, group1_pathWords53, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group1_pathWords53.checked 17902106395159 = true from checked_of_cells (cells := group1_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w483, some w2334, some w2754,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w1555, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11141, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group1_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181750833, 31763634225, 36344863281,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41398265124, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2453173844, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group1_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108426903, group1_pathWords54, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group1_pathWords54.checked 17902108426903 = true from checked_of_cells (cells := group1_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w4777, some w281, some w1421,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1996, some w162, some w365, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w1389, none, none, none, none, none, none, none, none, some w140, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w5787,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14770
]
private def group1_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2740353060, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740353065
]⟩

private def group1_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108427031, group1_pathWords55, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group1_pathWords55.checked 17902108427031 = true from checked_of_cells (cells := group1_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w4345, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, none, some w584, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group1_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32365631025, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 0, 41392043604, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group1_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108430871, group1_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group1_pathWords56.checked 17902108430871 = true from checked_of_cells (cells := group1_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w1678, some w3299, some w3, none, none, none, none, some w443, some w2098, none, none,
  some w26, some w2, none, some w845, some w624, some w453, some w354, some w50, none, none, none, some w1369,
  none, some w11662, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, some w311, some w8075, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3004, some w7020,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w2893, some w1204, none, none, some w950, some w51, some w15, some w1224, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w14952, some w2746, some w3531, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w3999, some w15404, none, none, none, none,
  none, some w992, some w86, some w958, some w4177, some w9395, none, none, none, none, none, none,
  some w1022, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w5772, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, some w3515, none, none, none, none, none,
  none, none, none, none, some w2112
]
private def group1_pathWords57 : PathTable 10 := ⟨#[
  0, 178837218625, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508216715650, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 298082011555, 0, 434890090915, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662366680660, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662272676950, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22573230499, 27180632355,
  31763540355, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 40854713940, 43891390036, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41392042309, 45402845509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985221506, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 2553418838, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩

private def group1_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108459535, group1_pathWords57, 3, [1, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group1_pathWords57.checked 17902108459535 = true from checked_of_cells (cells := group1_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w2145, some w2334, some w4357,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1376, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24524, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group1_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27181811505, 31763634225, 36813760305,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2450749012, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group1_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108557847, group1_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group1_pathWords58.checked 17902108557847 = true from checked_of_cells (cells := group1_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w907, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w260, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w3149, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w203, some w692, none, none, some w267, none,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, some w1066, some w1922, some w7425, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, some w193, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group1_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27186991665, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390606149, 45400426309, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 2557891617, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group1_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108688919, group1_pathWords59, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group1_pathWords59.checked 17902108688919 = true from checked_of_cells (cells := group1_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2334, some w4590,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11141, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14779
]
private def group1_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634225, 36327037489,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2453173844, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743555113
]⟩

private def group1_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108951063, group1_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group1_pathWords60.checked 17902108951063 = true from checked_of_cells (cells := group1_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w11650, some w797, some w132, some w721, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w3330, none, none, none, none, some w8008, none,
  none, some w97, none, some w135, none, none, none, none, none, some w8016, none, none,
  none, some w8758, none, none, none, none, none, none, some w8027, none, some w1513, some w758,
  none, none, none, none, none, none, none, none, none, some w1679, none, none,
  none, none, none, none, none, none, some w1494, some w1804, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, some w11432,
  some w80, some w4830, none, none, some w6093, some w51, some w15, some w258, some w708, some w1199, some w85, some w204,
  none, none, none, some w134, none, some w15007, some w1742, some w15153, some w5025, some w19292, none, none,
  none, none, some w18205, some w11329, none, some w407, some w343, some w474, none, none, none, none,
  none, some w18348, some w9245, some w284, some w2080, some w1100, none, none, none, none, none, none,
  some w18479, some w27662, some w1175, some w1875, none, none, none, none, none, none, none, some w18660,
  none, some w2549, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7816
]
private def group1_pathWords61 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371384887585, 434926880545, 508224447265, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371281078660, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  442939119685, 0, 0, 0, 728067286885, 0, 0, 0, 0,
  0, 0, 489956148310, 0, 662249636950, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 36816966705,
  40926266145, 45504358177, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 27187947939,
  31764025875, 35524127139, 40874963475, 45504358179, 0, 0, 0, 0, 23211876660,
  27683694980, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27792642885, 30622259269, 36946650981, 41390602309, 45507285829, 0, 0, 0,
  0, 0, 0, 32365425750, 36282446934, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36810474855, 0, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737268040
]⟩

private def group1_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112686631, group1_pathWords61, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group1_pathWords61.checked 17902112686631 = true from checked_of_cells (cells := group1_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w30106, none, some w3, some w11650, none, some w132, some w1472, none, some w13, none, none,
  none, some w2, none, none, some w131, none, some w8074, some w12, none, none, none, some w1490,
  none, none, some w11687, none, none, some w32778, none, none, none, none, some w30414, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w30683, none, none,
  none, some w13477, none, none, none, none, none, none, some w31001, none, none, none,
  none, none, none, none, none, none, none, some w31224, some w5359, some w15762, none, none,
  none, none, none, none, none, none, none, some w1804, none, none, none, none,
  none, none, none, none, none, some w10466, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, none,
  some w80, some w449, none, none, none, some w51, some w15, some w258, some w708, some w2977, some w85, some w13187,
  none, none, none, some w134, some w3058, some w18276, some w1742, none, some w28277, none, none, none,
  none, none, some w18205, some w26835, none, none, some w3997, some w1009, none, none, none, none,
  none, some w18348, some w27280, none, some w1057, some w5047, none, none, none, none, none, none,
  some w18479, some w27510, some w5283, some w15475, none, none, none, none, none, none, none, some w18660,
  some w28442, some w2549, none, none, none, none, none, none, none, none, some w28259, some w29723,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w2325, none, none, none, none, some w12667, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23726, none, none, none, none, some w7284,
  none, none, none, none, none, none, none, none, none, some w25667
]
private def group1_pathWords62 : PathTable 10 := ⟨#[
  0, 178832893825, 0, 298089816865, 371384887585, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  662303045650, 728121033490, 0, 0, 0, 298089261475, 0, 0, 508223891875,
  0, 0, 726411994435, 0, 0, 0, 0, 371381672500, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444548621125, 0, 0, 0, 726406563685, 0, 0, 0, 0,
  0, 0, 515708171350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 554749347175, 662265415015, 728016045415, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244080425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 0,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  36344969874, 40926266130, 43827755026, 0, 0, 0, 18630611475, 23211354531, 27187554723,
  31764025875, 0, 39217227075, 0, 0, 0, 0, 0, 23211876660,
  27784288820, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792642885, 32231760709, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365425750, 34671834198, 41391588438, 45501002838, 0, 0,
  0, 0, 0, 0, 0, 36810474855, 40821278055, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 39211783800, 45402576504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450722081, 0, 0,
  0, 0, 2739234689, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450709556, 0, 0, 0, 0, 2736289364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843812677
]⟩

private def group1_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902114718247, group1_pathWords62, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group1_pathWords62.checked 17902114718247 = true from checked_of_cells (cells := group1_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group1_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, some w1472, some w485, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  some w196, some w13477, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w325, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w2672, none,
  some w80, some w41, none, none, some w17, some w51, some w15, some w258, some w708, some w2977, some w85, some w204,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w10330, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17489, some w1307, some w351, none, none, none, none, none, none,
  none, none, some w10024, some w427, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group1_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 581519517985, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726406563685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763704097, 0,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827755049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2182301031, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2452903544,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group1_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902116815415, group1_pathWords63, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group1_pathWords63.checked 17902116815415 = true from checked_of_cells (cells := group1_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch49 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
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
  none, some w65, some w3299, some w3, none, none, some w132, none, some w443, some w464, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w527, some w50, none, none, none, some w1490,
  some w2687, none, some w11687, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w7494, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, some w3058, some w5535, some w1742, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w7957, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6837, some w2065, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, some w9141, none,
  none, none, none, none, none, none, none, none, some w24816
]
private def group2_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 298089261475, 371384723875, 0, 508223891875,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662272296295, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211354531, 27787340195,
  31764025875, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41392018518, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411186, 1418306322, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 2451076692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587001157
]⟩

private def group2_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902118912527, group2_pathWords0, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords0.checked 17902118912527 = true from checked_of_cells (cells := group2_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, some w11650, none, some w132, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, some w131, some w453, some w354, some w12, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, none,
  some w650, some w13478, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w245, some w11360, none,
  some w80, some w449, none, none, some w950, some w51, some w15, some w258, some w708, some w2977, some w85, some w771,
  none, none, none, some w134, some w6898, some w5535, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w1849, some w2900, none, none, none, none,
  none, some w992, some w86, none, some w28275, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w1873, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w6831, none, some w295,
  some w2325, none, none, none, none, none, none, none, none, some w1498, some w4307, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485
]
private def group2_pathWords1 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 371384887585, 0, 508224447265, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508224447250, 581519358610,
  662372242450, 728121033490, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726407546725, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27188110113, 31763695905, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  36344969874, 40926266130, 43896951826, 0, 0, 0, 18630611475, 23211876675, 27787340195,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 39212779365, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391573110, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 596075841, 0, 1164411681, 1450722081, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1450722066, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716
]⟩

private def group2_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902121009711, group2_pathWords1, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group2_pathWords1.checked 17902121009711 = true from checked_of_cells (cells := group2_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19493, some w132, none, none, some w464, none, none,
  some w26, some w2, some w4399, some w477, some w131, some w453, some w7010, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w19492, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w19567, none, none, some w15739,
  none, none, none, none, none, none, none, some w19620, none, some w11780, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w19881, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w18471, some w1421,
  some w18798, some w141, none, none, some w950, some w51, some w15, some w258, some w851, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w3060, none, some w684, some w1276, none, none, none, none,
  none, some w992, some w18470, none, some w9333, some w1542, none, none, none, none, none, none,
  some w1022, some w18550, some w1873, some w13249, none, none, none, none, none, none, none, some w904,
  some w11474, some w13250, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6847, none, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group2_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444601706785, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371384728210, 444690813970, 508224447250, 581519358610,
  662320940050, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444597443125, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 516489323350, 0, 0, 726406613110, 0, 0, 0,
  0, 0, 0, 0, 567247779175, 0, 728065258855, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701530390825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 32284846369, 36344932641,
  39247575105, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31763108372, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32280582709, 0, 39243253605, 43789879141, 0, 0, 0,
  0, 0, 0, 32365548630, 35452986198, 41391573110, 45504078678, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40870491495, 45504083303, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985251617,
  0, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group2_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112621327, group2_pathWords2, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords2.checked 17902112621327 = true from checked_of_cells (cells := group2_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w148, some w38, some w11, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, none, some w127,
  some w196, some w568, none, none, none, none, none, none, some w5, none, none, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w202, some w245, some w3660, none,
  some w79, some w283, none, none, some w17, some w51, some w203, some w258, some w708, none, some w267, none,
  none, none, none, some w134, some w11298, some w1311, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w7425, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8385, none, none, none, some w193, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w24525, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group2_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 22675039009, 27188110113, 31764025905, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23207645715, 27186991635,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45400426309, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450476321, 0, 0,
  0, 2557891617, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2450753349, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group2_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902121271831, group2_pathWords3, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords3.checked 17902121271831 = true from checked_of_cells (cells := group2_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, some w132, none, none, some w2098, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w354, some w50, none, none, none, some w1490,
  some w2687, none, some w11687, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, some w598, some w2368, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5359, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  some w2893, none, none, none, some w950, some w51, some w15, some w258, some w708, none, some w124, some w771,
  none, none, none, some w134, some w3058, some w5535, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, some w3997, some w1009, none, none, none, none,
  none, some w992, some w86, none, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, some w5283, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w2065, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, some w9141, none,
  none, none, none, none, none, none, none, none, some w14710
]
private def group2_pathWords4 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 298089261475, 371384723875, 0, 508223891875,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265415015, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  39250781505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 23211354531, 27787340195,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 39243511380, 43790136916, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391588438, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1418306322, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2451076692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586974277
]⟩

private def group2_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902123106831, group2_pathWords4, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords4.checked 17902123106831 = true from checked_of_cells (cells := group2_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w1678, some w3299, some w3, none, none, some w132, none, some w443, some w2098, none, none,
  some w26, some w2, some w4399, none, some w131, some w453, some w354, some w50, none, none, none, none,
  some w2687, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w907, none, none, none, none, none, some w31, none, none,
  some w650, some w4866, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2564, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  some w2893, some w1204, none, none, some w950, some w51, some w15, some w258, some w708, none, some w124, some w771,
  none, none, none, some w134, none, some w5535, some w1742, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w2987, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w5862, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, some w2065, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5485, none, none, none, some w11141, none,
  none, none, none, none, none, none, none, none, some w12631
]
private def group2_pathWords5 : PathTable 10 := ⟨#[
  0, 178837218625, 251566449985, 298089816865, 0, 0, 508224447265, 0, 662272697665,
  726445548865, 0, 0, 251665994770, 298089816850, 371384728210, 0, 508224447250, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 371384723875, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726438020965, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662366668135, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  39250781505, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 0, 27787340195,
  31764025875, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41397916758, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 43891377511, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 1418306322, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 0, 2453173844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2587369797
]⟩

private def group2_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902125203983, group2_pathWords5, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group2_pathWords5.checked 17902125203983 = true from checked_of_cells (cells := group2_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w245, some w3660, none,
  some w79, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w267, none,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w1623, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w1702, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, none, none, none, some w11141, none,
  none, none, none, none, none, none, none, none, some w7808
]
private def group2_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1418306337, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 0, 0, 0, 2453173844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586912837
]⟩

private def group2_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902125203991, group2_pathWords6, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords6.checked 17902125203991 = true from checked_of_cells (cells := group2_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w3559,
  some w112, some w3433, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w3444,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, some w10153, some w275, some w1421,
  some w79, some w141, none, none, some w436, some w51, some w15, some w3658, some w289, some w2753, none, some w142,
  none, none, none, some w134, none, some w3528, none, some w2499, some w16, some w1251, none, none,
  none, none, some w73, some w406, some w11386, some w1996, some w162, some w1131, none, none, none, none,
  none, some w400, some w21, none, none, some w588, none, none, none, none, none, none,
  some w479, some w23, some w4371, some w13215, none, none, none, none, none, none, none, some w662,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12648
]
private def group2_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690813220,
  508292641060, 581516372260, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 27788552481, 31768290081, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 31768290066,
  36344773266, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27792655635,
  0, 36344768931, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27256303908, 32373952804, 36344932644, 40926261540, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41391577206, 45402380406, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844082737, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904854
]⟩

private def group2_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129398615, group2_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group2_pathWords7.checked 17902129398615 = true from checked_of_cells (cells := group2_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1855, some w1543, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w757, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w15035, some w275, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, none,
  none, none, none, some w134, some w319, some w2596, some w3659, some w324, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w266, some w6946, some w474, none, none, none, none,
  none, some w146, some w21, none, some w4610, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w12540, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group2_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444617366065, 507415927345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27788483121, 31768290081, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27788585379,
  31713495459, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41391913044, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390598021, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985516081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group2_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129400471, group2_pathWords8, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group2_pathWords8.checked 17902129400471 = true from checked_of_cells (cells := group2_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w59, some w148, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w2806, some w275, some w188,
  some w11527, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, some w12987, some w10301, some w2550, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w10181, some w23, some w2151, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w7431, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w12540, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11229
]
private def group2_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 517983327265, 581519448625, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 26752865313, 31768290081, 36946990113,
  41396176161, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36343288404, 41396176164, 45505458468, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 41390594166, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1985516081,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844074855
]⟩

private def group2_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129402519, group2_pathWords9, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group2_pathWords9.checked 17902129402519 = true from checked_of_cells (cells := group2_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w148, some w695, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8472, some w14, some w2806, some w275, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, some w3680, some w142,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1996, some w162, some w2550, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w10181, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w8617,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, some w23997, none, none, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w6053, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17879
]
private def group2_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519448625, 662338819105,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18579163425, 23211909921, 26752865313, 31768290081, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 41396176194, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36344932644, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 1983220001,
  0, 0, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2018914596, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837730151
]⟩

private def group2_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129402647, group2_pathWords10, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords10.checked 17902129402647 = true from checked_of_cells (cells := group2_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w1855, some w59, some w148, some w695, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, some w757, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12796, some w14, some w2806, some w275, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, some w3680, none,
  none, none, none, some w134, some w319, some w2596, some w3659, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w266, some w6946, some w2550, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w10181, some w23, some w1710, some w2303, none, none, none, none, none, none, none, some w10201,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w9387, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w2017, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7274, some w5793,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group2_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444617366065, 517983327265, 581519448625, 662338819105,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 662249568340, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18666370593, 23211909921, 26752865313, 31768290081, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 41396176194, 0, 0, 0, 0, 18630611475, 22588918179, 27788585379,
  31713495459, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36946650708, 41391913044, 45505458468, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32300505654, 36946650198, 41391773814, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 35771753319, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43863528489, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2587251745, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555785508, 2844091172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group2_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129404439, group2_pathWords11, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords11.checked 17902129404439 = true from checked_of_cells (cells := group2_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w1421,
  some w79, some w141, none, none, some w17, some w273, some w15, some w2168, some w289, none, none, some w142,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w355, some w1485,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538
]
private def group2_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116
]⟩

private def group2_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902129922839, group2_pathWords12, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords12.checked 17902129922839 = true from checked_of_cells (cells := group2_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w2212,
  some w418, some w2153, none, none, some w17, some w273, some w15, some w2168, some w289, some w246, none, some w2173,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, some w10202, some w2679, some w10364, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w355, some w19208,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w11232, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7779, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17874
]
private def group2_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36947055649,
  41397146657, 45505475361, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  36947060034, 0, 45505475346, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 35810158884, 40892838180, 45505524004, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45400421976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844095265, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358756, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837526358
]⟩

private def group2_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902130053655, group2_pathWords13, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group2_pathWords13.checked 17902130053655 = true from checked_of_cells (cells := group2_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w148, none, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, some w559, some w1254,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, some w12752, some w414, some w11283, some w202, some w1971, some w2254, some w4590,
  some w79, some w41, none, none, some w17, some w11282, some w203, some w2168, some w2253, none, none, none,
  none, none, none, some w9208, none, some w10148, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, none, some w474, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w2217, none, none, none, none, none, none,
  some w96, some w23, some w5567, some w2082, none, none, none, none, none, none, none, some w286,
  some w35, some w13168, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, none, none, none, some w9161,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8440
]
private def group2_pathWords14 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 662249437270, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9786923569, 15729120289, 19151823649, 22675039009, 27741758241, 31231419169, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 19151823634, 22675038994, 27741758226, 31231419154,
  0, 0, 0, 0, 0, 0, 19165385235, 0, 27721765395,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774478149, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589782, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477639, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 0, 0, 0, 2737407828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735884118
]⟩

private def group2_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902130184727, group2_pathWords14, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group2_pathWords14.checked 17902130184727 = true from checked_of_cells (cells := group2_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w15035, some w275, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w289, none, none, none,
  none, none, none, some w134, none, some w2596, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w406, some w956, none, some w584, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, some w2151, some w1069, none, none, none, none, none, none, none, some w200,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, some w12540, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group2_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27788483121, 31768290081, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390594166, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 1985516081,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group2_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902133592727, group2_pathWords15, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords15.checked 17902133592727 = true from checked_of_cells (cells := group2_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2168, some w289, none, none, none,
  none, none, none, some w134, none, some w2596, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w4821, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, some w1411, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3953
]
private def group2_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774477671, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703519012
]⟩

private def group2_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902134116887, group2_pathWords16, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords16.checked 17902134116887 = true from checked_of_cells (cells := group2_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w477, none, some w453, some w354, some w50, none, none, none, none,
  none, some w4194, none, some w279, none, some w56, none, none, none, none, some w27, some w15562,
  some w699, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w11767,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w10153, some w275, some w1421,
  some w2893, some w141, none, none, some w950, some w51, some w15, none, some w289, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w3531, none, some w123, some w93, none, none,
  none, none, some w787, some w986, some w11355, none, some w684, some w1276, none, none, none, none,
  none, some w992, some w86, none, none, some w1851, none, none, none, none, none, none,
  some w1022, some w90, some w13069, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14553, some w24036, none, none, some w12730,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405, none, none, some w1738, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group2_pathWords17 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 444617271715, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444616839700,
  508292641300, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726407657590, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27788552481, 31768290081, 36344932641,
  39250781505, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  31763540355, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27256304148, 31762977300, 0, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39212890230, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782356, 1985491476, 0, 0, 2844078612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126, 0, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group2_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902137787151, group2_pathWords17, 3, [3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group2_pathWords17.checked 17902137787151 = true from checked_of_cells (cells := group2_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2002, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w15016, some w275, some w15155,
  some w1482, some w2153, none, none, some w17, some w51, some w15, some w5533, some w289, some w246, some w267, some w2173,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w10202, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w140, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w5497, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5505
]
private def group2_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443364693025, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27253778721, 31768290081, 35810158881,
  40860275745, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27710293314, 31768290066,
  36947060034, 41398265154, 45505475346, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 35810158884, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2555802401, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441001
]⟩

private def group2_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902137917975, group2_pathWords18, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords18.checked 17902137917975 = true from checked_of_cells (cells := group2_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, none, some w387, none, some w148, some w38, some w11, none, none,
  none, some w382, none, some w386, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w907, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w559, some w6226,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12801, some w202, some w18320, some w2254, none,
  some w79, some w283, none, none, some w17, some w3969, some w203, some w4996, some w2253, none, some w267, none,
  none, none, none, some w9208, none, some w10148, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w7425, none, none, none, none, none, none,
  some w96, some w23, some w7934, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w29711, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, none, none, some w193, some w3267, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group2_pathWords19 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 0, 443548279585, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165385265, 22675039009, 27721765425, 31231419169, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  0, 41398265154, 0, 0, 0, 0, 19165385235, 0, 27721765395,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45400426309, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 39212053590, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45400425799, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 0,
  0, 2557891617, 2844082737, 0, 0, 0, 0, 0, 0,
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

private def group2_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902138049047, group2_pathWords19, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group2_pathWords19.checked 17902138049047 = true from checked_of_cells (cells := group2_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w4590,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w2168, some w289, none, some w267, none,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w5839, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14779
]
private def group2_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36327037489,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743555113
]⟩

private def group2_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902138311191, group2_pathWords20, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords20.checked 17902138311191 = true from checked_of_cells (cells := group2_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w146, some w1945, none, none, some w588, none, none, none, none, none, none,
  some w159, some w23, none, some w3414, none, none, none, none, none, none, none, some w200,
  some w35, some w13188, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10097
]
private def group2_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43843229799, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844152612
]⟩

private def group2_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162953111, group2_pathWords21, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords21.checked 17902162953111 = true from checked_of_cells (cells := group2_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w1656, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, some w319, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w13188, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w10097
]
private def group2_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 509115323425, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43843229799, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844152612
]⟩

private def group2_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162955031, group2_pathWords22, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords22.checked 17902162955031 = true from checked_of_cells (cells := group2_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w801, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w12987, some w2214, some w165, none, none, none, none,
  none, some w146, some w1945, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group2_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36343288404, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group2_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162956951, group2_pathWords23, 3, [3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords23.checked 17902162956951 = true from checked_of_cells (cells := group2_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w13188, none, none, none, none, none, none, none, none, some w348, some w8617,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, some w12567, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14646
]
private def group2_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43843229799, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  2271433761, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300859239
]⟩

private def group2_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162957079, group2_pathWords24, 3, [0, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords24.checked 17902162957079 = true from checked_of_cells (cells := group2_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w4345, some w188,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w319, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, none, some w165, none, none, none, none,
  none, some w671, some w21, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group2_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group2_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162958871, group2_pathWords25, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords25.checked 17902162958871 = true from checked_of_cells (cells := group2_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w1680, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8726, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w11243, some w489, some w342, some w2535, none, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w4599, none, some w474, none, none, none, none,
  none, some w146, some w1945, some w871, none, some w3069, none, none, none, none, none, none,
  some w321, some w2759, none, none, none, none, none, none, none, none, none, some w376,
  some w2896, some w11562, none, none, none, none, none, none, none, none, some w11511, some w3292,
  none, none, none, none, none, none, none, none, none, some w11563, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6387,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2282
]
private def group2_pathWords26 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662249490055, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10006075953, 15729054753, 18631729953, 22658261793, 0, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650468, 0, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 36946650213, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 43774199431, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593128, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1183425313, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371045
]⟩

private def group2_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162961047, group2_pathWords26, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group2_pathWords26.checked 17902162961047 = true from checked_of_cells (cells := group2_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, some w254, none, none, none,
  none, none, none, some w134, some w2330, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w671, some w21, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377
]
private def group2_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661
]⟩

private def group2_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162965015, group2_pathWords27, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords27.checked 17902162965015 = true from checked_of_cells (cells := group2_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w146, some w1945, none, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group2_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group2_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902167147159, group2_pathWords28, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group2_pathWords28.checked 17902167147159 = true from checked_of_cells (cells := group2_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1421,
  some w1905, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2216, some w3414, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8405
]
private def group2_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022839126
]⟩

private def group2_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902167147287, group2_pathWords29, 3, [0, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords29.checked 17902167147287 = true from checked_of_cells (cells := group2_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w135, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2281, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group2_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451860772, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group2_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902167149079, group2_pathWords30, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords30.checked 17902167149079 = true from checked_of_cells (cells := group2_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2612, some w148, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w135, none, none, none, none, none, some w4, some w198, none,
  some w1101, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w2535, some w483, some w820, some w4586,
  some w79, some w41, none, none, some w17, some w349, some w2592, none, none, none, none, none,
  none, none, none, some w134, some w2330, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, some w871, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1640, none, some w850, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group2_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 22658261793, 27181750833, 31763634737, 36058602033,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 22658261778, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22657143315, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36946650213, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1451860769, 0, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group2_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902167155223, group2_pathWords31, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group2_pathWords31.checked 17902167155223 = true from checked_of_cells (cells := group2_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w2334, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1555, some w2900, none, none, none, none,
  none, some w146, some w1945, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w850, none, none, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7832
]
private def group2_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634225, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41398265124, 45402846804, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1988731681,
  0, 0, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944295
]⟩

private def group2_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902171341463, group2_pathWords32, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords32.checked 17902171341463 = true from checked_of_cells (cells := group2_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w281, some w1421,
  some w2604, some w141, none, none, some w17, some w349, some w15, some w373, some w3062, none, some w267, some w142,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w1996, some w162, some w2174, none, none, none, none,
  none, some w671, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7293
]
private def group2_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 32373953569, 36344932641,
  41398195233, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 31819707714,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36344932644, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837525863
]⟩

private def group2_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902171341591, group2_pathWords33, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords33.checked 17902171341591 = true from checked_of_cells (cells := group2_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w2612, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w2334, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w319, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, some w266, some w1849, some w2220, none, none, none, none,
  none, some w671, some w21, none, some w1577, some w1851, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w850, none, none, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w11226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group2_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517094939185, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31763634225, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 36946650708, 39212054100, 45503030868, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41398264389, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1988731681,
  0, 0, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2843944532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group2_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902171343383, group2_pathWords34, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords34.checked 17902171343383 = true from checked_of_cells (cells := group2_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w907, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w4345, some w188,
  some w2604, some w1404, none, none, some w17, some w349, some w15, none, some w254, none, some w267, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w1849, some w165, none, none, none, none,
  none, some w671, some w21, some w1872, some w160, some w2084, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12678
]
private def group2_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32365631025, 36946990113,
  41398195233, 45503370273, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 36343288389, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743489577
]⟩

private def group2_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902171345431, group2_pathWords35, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords35.checked 17902171345431 = true from checked_of_cells (cells := group2_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2612, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w907, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w2334, some w4586,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, none, none, some w267, none,
  none, none, none, some w134, none, none, some w2673, some w324, some w16, some w392, none, none,
  none, none, some w510, some w22, some w484, none, some w584, some w326, none, none, none, none,
  none, some w671, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12678
]
private def group2_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517094939185, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 31763634225, 36058602033,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  32318433699, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 31819706660, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1988731681,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743489577
]⟩

private def group2_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902175535639, group2_pathWords36, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords36.checked 17902175535639 = true from checked_of_cells (cells := group2_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, none, none, none, some w13, none, none,
  some w26, some w2, some w824, some w600, none, some w1559, none, some w12, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w19639, none, some w580, none, none, none, none, none, some w2307, none, none,
  none, none, none, none, none, none, none, none, some w2456, none, none, some w15722,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, some w32770, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1644, some w7363,
  some w80, some w1037, none, none, some w1898, some w683, some w15, some w1845, some w4151, none, some w85, some w88,
  none, none, none, some w678, none, some w26877, none, some w6131, some w123, some w176, none, none,
  none, none, some w201, some w82, some w18427, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w7357, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w7928, none, none, none, none, none, none, none, none, none, some w200,
  some w8587, some w29705, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2799, some w14520, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12496, some w1569, none, none, none, none,
  none, none, none, none, none, some w17379
]
private def group2_pathWords37 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517420820, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 701239498870, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 726188316280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373949729, 36344838801,
  40926266145, 45507564081, 0, 0, 14049315090, 18630611250, 23211909906, 27793175570, 31763704082,
  0, 40926266130, 45507564562, 0, 0, 0, 18630611235, 0, 27792590115,
  0, 36344830371, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31761606932, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 45386769767, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413202, 1450742066, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742068, 1737073428, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737036581
]⟩

private def group2_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827408559, group2_pathWords37, 3, [1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords37.checked 17901827408559 = true from checked_of_cells (cells := group2_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, some w1328, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w31413, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, some w3446, none, none, none, none, none, none, some w5, none, none, some w15722,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32766, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, none, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1320, some w22, none, none, none, some w2175, none, none, none, none,
  none, some w146, none, none, none, some w1203, none, none, none, none, none, none,
  none, none, none, some w9385, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14478,
  some w1410, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, some w17378, none, none, none, some w1198,
  none, none, none, none, none, some w17379, none, none, none, some w17776, none, none,
  none, none, none, none, none, none, none, some w25463
]
private def group2_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517285940, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701239498870, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726172587640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 0, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 0, 0, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 0, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1112963217, 1450744369, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 1737036580, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 1737036581, 0, 0, 0, 2736359269, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836611670
]⟩

private def group2_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827408567, group2_pathWords38, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords38.checked 17901827408567 = true from checked_of_cells (cells := group2_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w1044, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w3079,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w13455,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w1572, some w1421,
  none, some w141, none, none, some w950, some w683, some w15, some w10155, some w851, some w5266, some w124, some w142,
  none, none, none, some w134, none, some w3976, some w1166, some w8534, some w123, some w176, none, none,
  none, none, some w787, some w82, some w8524, some w18620, some w684, some w920, none, none, none, none,
  none, some w146, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w90, none, some w19107, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17219, none, none, none,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, some w24299,
  none, some w4558, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690813460,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700704725110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373941569, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630611250, 23211909906, 27792590130, 32373953554,
  36344932626, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792659475,
  31763540387, 36344961315, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 32373953044, 36344899860, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43841067126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 895977746, 0, 0, 0,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 2271553811, 0, 2844222755, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364279695, group2_pathWords39, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords39.checked 17902364279695 = true from checked_of_cells (cells := group2_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w281, some w7363,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w6888, none, some w8495, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w7881, none, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, none, some w19107, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14478,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23820, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group2_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373953569, 36344838801,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 17807411475, 0, 27792581715,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43841067126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1112963217, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1698337060, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group2_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827408791, group2_pathWords40, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords40.checked 17901827408791 = true from checked_of_cells (cells := group2_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w1328, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w461, none, none, none, none, none, some w4, none, some w31375,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w13461, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w1739, some w1501, some w14, some w448, some w2539, some w1286,
  some w80, some w41, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w5243, none, some w12935, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w27729, none, some w6516, none, none, none, none,
  none, some w1479, some w21, none, some w1182, some w2128, none, none, none, none, none, none,
  some w1502, some w23, none, some w9385, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29697,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3513, some w250, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w25464, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group2_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581466432325, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701243726215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13494548625, 18162939425, 23211909921, 27793175585, 31763610257, 36946859553,
  40926266145, 45507564577, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 22588918035, 0,
  32364455235, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36341652020, 0, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45385787000,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023371809,
  2271560481, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2836611687,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group2_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827410487, group2_pathWords41, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords41.checked 17901827410487 = true from checked_of_cells (cells := group2_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, none, some w1328, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, some w1103, none, none, none, some w1360,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, some w13370, none, some w667, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w1955, none, none, some w10465,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, some w794, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w1739, some w1310, some w14, none, some w1690, none,
  some w79, some w41, none, none, some w436, some w683, some w15, none, some w1413, some w10213, none, some w1132,
  none, none, none, some w678, some w5243, some w26878, some w2333, none, some w16, some w1251, none, none,
  none, none, some w1320, some w22, some w27190, some w4163, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w27733, none, some w2304, none, none, none, none, none, none,
  some w479, some w3995, none, none, none, none, none, none, none, none, none, some w662,
  some w4815, some w1347, none, none, none, none, none, none, none, none, some w711, some w4010,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17255,
  some w1410, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w11210,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group2_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 700507972930, 0, 0, 0, 296661518755, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 581516763940, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 700688996470, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13494548625, 17825307185, 23211909921, 0, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630611250, 23211909906, 0, 32373937474,
  36344797746, 0, 45507563826, 0, 0, 0, 18630611235, 22588918035, 27792593955,
  31763601827, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211873060,
  27793174820, 31760950052, 36946662948, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36341786901, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946662438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390785127, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164065425, 1450744369, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2836604500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group2_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827410519, group2_pathWords42, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group2_pathWords42.checked 17901827410519 = true from checked_of_cells (cells := group2_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w2539, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, some w8601,
  none, none, none, some w18086, some w5243, none, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, some w266, none, some w6516, none, none, none, none,
  none, some w146, some w21, none, none, some w29197, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w17251,
  some w1410, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group2_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 31763610257, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 43781748306, 0, 0, 0, 18562386195, 22588918035, 0,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 36946650708, 0, 43781748260, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43781748261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1160149137, 1450744369, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group2_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827410583, group2_pathWords43, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group2_pathWords43.checked 17901827410583 = true from checked_of_cells (cells := group2_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32767, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25961, some w291, some w14, some w4777, some w281, some w1421,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w134, some w5243, some w8495, some w2333, some w8535, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w7881, some w15181, some w162, some w365, none, none, none, none,
  none, some w1479, some w21, some w27730, none, some w919, none, none, none, none, none, none,
  some w27334, some w23, none, some w3414, none, none, none, none, none, none, none, some w27887,
  some w35, some w29699, none, none, none, none, none, none, none, none, some w28253, some w1485,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w2067, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w25466,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7292
]
private def group2_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726173755000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14296709265, 18630611505, 23211909921, 27792655665, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611475, 22588918035, 27792581715,
  31763601827, 36344965395, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 36344895780, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36341652021, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32364516390, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36795925095, 41390589287, 45385859687, 0,
  0, 0, 0, 0, 0, 0, 0, 38978987640, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2309182497, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2836616740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604536
]⟩

private def group2_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364281623, group2_pathWords44, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group2_pathWords44.checked 17902364281623 = true from checked_of_cells (cells := group2_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w59, some w1328, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, some w1739, some w139, some w14, some w448, some w2539, some w188,
  some w80, some w3073, none, none, some w1898, some w683, some w15, none, some w4151, none, some w85, some w204,
  none, none, none, some w678, some w9219, none, some w6919, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, none, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, some w9385, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29683,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3513, some w250, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24341, none, some w25457, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group2_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983327265, 581519424145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 13494548625, 18630613553, 23211909921, 27793175585, 31763610257, 36946990113,
  40926266145, 45507556385, 0, 0, 14049315090, 18630611250, 23211909906, 0, 31763704082,
  0, 40926266130, 45507564594, 0, 0, 0, 18630611235, 23211872835, 0,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 0, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43824289910, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384742520,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023371809,
  2271560481, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299675495, 0, 2836546407,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group2_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827412535, group2_pathWords45, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords45.checked 17901827412535 = true from checked_of_cells (cells := group2_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w13366, none, some w6582, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w6468, none, none, some w8601,
  none, none, none, some w6888, some w7311, none, some w6919, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w12936, some w5264, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w18613, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11053,
  none, none, none, some w11137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12575, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group2_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581492609620, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 22583805795, 0,
  32364447075, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32364520740, 36343288100, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288101, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1110866065, 0, 0, 0,
  2309186849, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299749668, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group2_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827412631, group2_pathWords46, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group2_pathWords46.checked 17901827412631 = true from checked_of_cells (cells := group2_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, some w422, some w1044, none, some w2472, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w11766, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w9197, some w691, some w8472, some w14, some w3153, some w3063, some w1421,
  none, some w141, none, none, some w950, some w18088, some w15, some w10155, some w851, some w607, some w3410, some w142,
  none, none, none, some w134, some w2882, some w3152, some w2889, some w8534, some w123, some w93, none, none,
  none, none, some w10123, some w82, some w3060, some w2676, some w684, some w546, none, none, none, none,
  none, some w992, some w86, some w27742, some w564, some w1274, none, none, none, none, none, none,
  some w10186, some w90, none, some w19108, none, none, none, none, none, none, none, some w11430,
  some w113, some w11597, none, none, none, none, none, none, none, none, some w11463, some w29707,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w24018, some w7791, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24349, none, some w25467, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group2_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 517983327250, 581519383090,
  0, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726407657080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147818305, 13581641025, 18579163425, 23211909921, 27792651585, 32365569345, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18579163410, 23211909906, 27792590130, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 18630611475, 22568077155, 27792643155,
  32365430115, 36344961315, 40926265635, 45507564563, 0, 0, 0, 0, 22388707860,
  27793175060, 31763108372, 36343288340, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36342763845, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365430070, 36946711638, 0, 43843164278, 0, 0,
  0, 0, 0, 0, 0, 36810543975, 41391572327, 45400478567, 0,
  0, 0, 0, 0, 0, 0, 0, 39212889720, 45386905208,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985194258, 2271433746, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299810663, 0, 2836681575,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group2_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902364283663, group2_pathWords47, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group2_pathWords47.checked 17902364283663 = true from checked_of_cells (cells := group2_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w1328, none, some w542, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w32757, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25770, some w1739, some w139, some w14, none, some w281, some w188,
  some w1448, some w141, none, none, some w1268, some w18088, some w15, some w7873, some w6468, some w5266, none, some w142,
  none, none, none, some w678, some w7311, some w8495, some w6919, none, some w16, some w92, none, none,
  none, none, some w26348, some w22, some w7881, some w5264, some w162, some w165, none, none, none, none,
  none, some w1479, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w27332, some w23, none, none, none, none, none, none, none, none, none, some w27881,
  some w35, some w29684, none, none, none, none, none, none, none, none, some w28242, some w6180,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w11053,
  none, none, none, some w12567, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6082
]
private def group2_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519424145, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726155998840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9751132305, 13494548625, 18630613553, 23211909921, 0, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 13313205570, 18579163410, 23211909906, 27792586050, 32364520770,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611235, 22583805795, 27792581715,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 22388707620,
  27793174820, 31763108132, 36343288100, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364447030, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36794815335, 41390589287, 45384749927, 0,
  0, 0, 0, 0, 0, 0, 0, 38961231480, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1110866065, 0, 0, 0,
  2271433761, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836543096
]⟩

private def group2_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827412759, group2_pathWords48, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group2_pathWords48.checked 17901827412759 = true from checked_of_cells (cells := group2_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, some w1559, none, some w12, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w461, none, none, none, none, none, some w4, none, none,
  none, some w3446, none, none, none, none, none, none, some w5, some w31312, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2591, none, some w139, none, none, none, some w18622,
  none, some w41, none, none, none, some w683, none, none, none, some w18657, none, some w204,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7914, none, some w8616, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12442, none, some w2524,
  none, none, none, some w250, none, some w2165, none, none, none, some w2799, none, none,
  none, some w1021, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24254, none, some w12655,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25465
]
private def group2_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519517970,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 701188638565, 0, 0, 0, 0,
  0, 0, 517982987350, 580384339030, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9468016785, 0, 18630613553, 0, 0, 0, 36344969873,
  0, 45507564577, 0, 0, 0, 18630611250, 0, 0, 0,
  36795864690, 0, 45507564594, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36795741780, 0, 45385676372, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646737, 0, 1135183649, 0, 0, 0,
  2271560481, 0, 2739234593, 0, 0, 0, 1164413202, 0, 0,
  0, 2271560466, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2267126324, 0, 2736359204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836611704
]⟩

private def group2_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827473975, group2_pathWords49, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group2_pathWords49.checked 17901827473975 = true from checked_of_cells (cells := group2_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w2539, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, some w8601,
  none, none, none, some w6888, none, some w6110, some w2333, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, some w7914, some w343, some w29194, none, none, none, none,
  none, some w146, some w21, some w284, none, some w7973, none, none, none, none, none, none,
  some w159, some w23, none, some w29195, none, none, none, none, none, none, none, some w200,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 31763610257, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 0, 27181680915,
  31763601827, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 36795741780, 41390601812, 43781747284, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43781747286, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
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

private def group2_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827474071, group2_pathWords50, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords50.checked 17901827474071 = true from checked_of_cells (cells := group2_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w477, none, some w1044, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w2831,
  none, some w2774, none, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31314, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32539, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3522, some w130, some w1443, some w14, some w1688, none, some w1575,
  some w1299, some w141, none, none, some w26074, some w683, some w15, some w10155, some w851, some w5266, some w124, some w142,
  none, none, none, some w678, some w767, some w26687, none, some w27890, some w123, some w93, none, none,
  none, none, some w3652, some w82, none, some w27774, some w684, some w1276, none, none, none, none,
  none, some w239, some w86, some w27652, none, some w929, none, none, none, none, none, none,
  some w232, some w18579, some w774, some w1195, none, none, none, none, none, none, none, some w3539,
  some w113, none, none, none, none, none, none, none, none, none, some w3851, some w29706,
  none, none, none, none, none, none, none, none, none, some w29241, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w3514, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w3055, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w10068
]
private def group2_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581519383090,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434774766100,
  0, 591150871060, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580418868310, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700740616600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306689, 15729124673, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  41391973697, 45507564321, 0, 0, 15721584242, 18630611250, 23211909906, 27792590130, 32373953554,
  36344932626, 40926265650, 45507564306, 0, 0, 0, 18630611235, 22567946659, 27180762915,
  0, 36796983075, 40926265635, 45507564563, 0, 0, 0, 0, 22457905684,
  27793175060, 0, 36344932628, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36276179269, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36274021206, 40921928790, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946919719, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394901624, 45386904184,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2309182482, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2844205910, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2740195960
]⟩

private def group2_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827474191, group2_pathWords51, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group2_pathWords51.checked 17901827474191 = true from checked_of_cells (cells := group2_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1443, some w14, some w1688, some w281, some w1575,
  some w79, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w678, none, some w6110, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w7881, some w27888, some w162, some w365, none, none, none, none,
  none, some w1479, some w21, some w284, none, some w7973, none, none, none, none, none, none,
  some w1502, some w18579, none, some w1195, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29700,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, some w2067, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w12655,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w12701
]
private def group2_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  40926265905, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611235, 0, 27181680915,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 36795934500, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36274021206, 0, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45385859704,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
  2309182497, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2736359204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836616824
]⟩

private def group2_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827474199, group2_pathWords52, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group2_pathWords52.checked 17901827474199 = true from checked_of_cells (cells := group2_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w13449, none, none, none, none, none, some w4, none, none,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w1310, some w14, none, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, none,
  none, none, none, some w14912, some w5243, some w6110, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, some w343, some w6516, none, none, none, none,
  none, some w1479, some w21, some w284, none, some w7973, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w1410, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9105, none, none, none, none, some w12655,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group2_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 700507956820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 17825307185, 23211909921, 0, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18625300755, 22588918035, 27181680915,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 41390601812, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36946650981, 0, 43781747269, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1450744369, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742052, 0, 0, 0, 0, 2736359204, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group2_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827475991, group2_pathWords53, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group2_pathWords53.checked 17901827475991 = true from checked_of_cells (cells := group2_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w15624, none, some w790, none, none, none, none, none, some w4, none, some w4644,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, some w5916, none, none,
  none, none, none, none, none, none, some w8, some w15737, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18040, some w139, some w14, none, some w2539, some w188,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, some w6468, none, none, none,
  none, none, none, some w678, some w7311, some w6110, some w6919, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4788, some w5264, some w1403, some w165, none, none, none, none,
  none, some w1479, some w21, some w18658, some w160, some w475, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w15204,
  some w35, some w15438, none, none, none, none, none, none, none, none, some w18792, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  none, none, none, some w9137, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17536, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4551
]
private def group2_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 580384339540, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 581492609605, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 701778499975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726174876280, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14583756945, 18630613553, 23211909921, 0, 31763610257, 36946990113,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 32364520770,
  0, 0, 0, 0, 0, 0, 18630611235, 22583805795, 27181680915,
  32364447075, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364443220, 36343288100, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36796002885, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795995175, 41390589287, 45385929767, 0,
  0, 0, 0, 0, 0, 0, 0, 38980108920, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 0, 0, 0,
  2309187361, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2299750180, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2741322360
]⟩

private def group2_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827478039, group2_pathWords54, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords54.checked 17901827478039 = true from checked_of_cells (cells := group2_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w1103, none, none, none, none,
  none, some w859, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w461, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w11704, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w139, some w14, none, some w2539, none,
  some w79, some w41, none, none, some w12774, some w683, some w15, none, none, none, some w1694, none,
  none, none, none, some w678, some w1741, none, some w2333, some w13008, some w16, some w13214, none, none,
  none, none, some w1320, some w22, none, some w1820, some w928, some w1746, none, none, none, none,
  none, some w1479, some w21, some w12977, none, some w1241, none, none, none, none, none, none,
  some w1502, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w11575, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group2_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700507972930, 0, 0, 0, 0, 0, 434900535715, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580250707030, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18630613553, 23211909921, 0, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 15721784642, 18630611250, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 18630611235, 22583675299, 0,
  31763601827, 36800189475, 40926265875, 45390124067, 0, 0, 0, 0, 23211873060,
  27793174820, 0, 36946671188, 41391584852, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36265669189, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group2_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827441175, group2_pathWords55, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group2_pathWords55.checked 17901827441175 = true from checked_of_cells (cells := group2_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w31336, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25793, some w1739, some w139, some w202, some w2075, some w281, none,
  some w4372, some w1335, none, none, some w1268, some w26239, some w203, some w26820, none, some w27677, none, some w1348,
  none, none, none, some w678, some w11297, some w4335, some w2333, some w27883, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w7881, some w27876, some w162, some w365, none, none, none, none,
  none, some w26815, some w21, some w27675, some w896, some w1675, none, none, none, none, none, none,
  some w27090, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w1467,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w1505, some w29679,
  none, none, none, none, none, none, none, none, none, some w29319, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  none, some w149, none, none, none, some w6869, none, none, none, none, none, some w312,
  none, none, none, some w17960, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group2_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929561430, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787751057, 13494548625, 18630613553, 22675039009, 27186993713, 32373953569, 0,
  41395057697, 45507433249, 0, 0, 13313205570, 19165063442, 22675038994, 27721443602, 0,
  36311378194, 0, 45507433234, 0, 0, 0, 18630611235, 23207221667, 27186991395,
  31763601827, 36794824275, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 36794750580, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27718162997, 32373936709, 36308097589, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 31173747542, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384684664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845632537, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 0, 1737073441, 0,
  0, 0, 2740352033, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2844214578, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group2_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827670807, group2_pathWords56, 3, [0, 1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group2_pathWords56.checked 17901827670807 = true from checked_of_cells (cells := group2_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1328, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w461, none, none, none, none, none, some w4, none, some w252,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, some w3885,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, some w15736, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14876, some w1310, some w202, some w6106, some w2539, none,
  some w79, some w41, none, none, some w1268, some w683, some w203, some w4774, none, none, none, none,
  none, none, none, some w678, some w14969, some w4335, some w2333, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w266, none, some w6516, none, none, none, none,
  none, some w1479, some w21, some w18654, some w3679, some w19205, none, none, none, none, none, none,
  some w1502, some w23, none, some w19085, none, none, none, none, none, none, none, some w15203,
  some w2024, some w15437, none, none, none, none, none, none, none, none, some w15254, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w4962, some w149, none, none, none, some w3818, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12522, none, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, some w3265
]
private def group2_pathWords57 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 726170752120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13527971985, 17825307185, 22675039009, 26381687345, 31763610257, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 22675038994, 27186991410, 0,
  0, 0, 0, 0, 0, 0, 18630611235, 23123691795, 27186991395,
  31763601827, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36946650708, 0, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795737925, 41390597957, 45385672517, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 43781747750, 0, 0,
  0, 0, 0, 0, 0, 36795737415, 41390597447, 45385672007, 0,
  0, 0, 0, 0, 0, 0, 0, 38975984760, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417189937, 1737073441, 0,
  0, 0, 2844213809, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737036357, 0, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2836603990
]⟩

private def group2_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827672599, group2_pathWords57, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group2_pathWords57.checked 17901827672599 = true from checked_of_cells (cells := group2_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w6580, none, none, none, none, none, none, some w34, some w906, none, some w32480,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, none, none, some w302, none, some w4590,
  none, some w41, none, none, none, none, none, some w303, none, some w6928, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w2899, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5867,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, none,
  none, some w149, none, some w751, none, some w1671, none, none, none, none, none, some w312,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6405, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group2_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700417935190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 0, 0, 27238441761, 0, 36327037489,
  0, 45507564577, 0, 0, 0, 0, 0, 27238441746, 0,
  36326947474, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 1737073426,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2300777558, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group2_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368159, group2_pathWords58, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords58.checked 17902096368159 = true from checked_of_cells (cells := group2_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w2539, some w10207,
  some w79, some w41, none, none, some w1268, some w273, some w15, some w303, none, none, none, some w13173,
  none, none, none, some w6888, none, some w18326, some w2333, some w12982, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, none, none, some w29196, none, none, none, none,
  none, some w146, some w21, none, none, some w1203, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w6958, none, none, none, none, none, none, none, some w286,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w355, some w9391,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2485,
  none, none, none, none, none, some w1671, none, none, none, some w2799, none, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group2_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763610257, 36327013009,
  40926265905, 45507564577, 0, 0, 13313205570, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 43781748034, 0, 0, 0, 17807411475, 0, 27737069987,
  31763601827, 36327004579, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 0, 0, 43781748004, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531697, 0, 0, 0,
  0, 0, 2844218401, 0, 0, 0, 1164413202, 0, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group2_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827932823, group2_pathWords59, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group2_pathWords59.checked 17901827932823 = true from checked_of_cells (cells := group2_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, some w5897, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w7502,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w302, none, some w10207,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w27697, none, some w1626, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w6958, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9391,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, some w2067, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23835, none, some w1476, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11125, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25456
]
private def group2_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581518922020, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 701491157110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27238441761, 0, 36327013009,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36326510884, 0, 45507490084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43790206806, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  2309182497, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702400292, 0, 2271555876, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2299733078, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836542840
]⟩

private def group2_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901827932951, group2_pathWords60, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group2_pathWords60.checked 17901827932951 = true from checked_of_cells (cells := group2_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1328, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w461, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w1560, none, some w3885,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, some w2539, some w10207,
  some w79, some w41, none, none, some w1268, some w273, some w203, some w303, none, none, none, some w13173,
  none, none, none, some w678, some w11297, some w4335, some w2333, some w12982, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, none, some w1746, none, none, none, none,
  none, some w1479, some w21, some w9299, some w896, some w5289, none, none, none, none, none, none,
  some w1502, some w23, some w5567, some w9379, none, none, none, none, none, none, none, some w286,
  some w35, some w1347, none, none, none, none, none, none, none, none, some w355, some w9391,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11125, none, some w3265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w9173
]
private def group2_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 700643309140, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403670, 0, 700643308630, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 31763610257, 36327013009,
  40926265905, 45507564577, 0, 0, 13313205570, 18648507154, 22675038994, 27238441746, 0,
  0, 0, 43781748034, 0, 0, 0, 18630611235, 23207221667, 27186991395,
  31763601827, 36327004579, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 0, 43781748308, 0, 0, 0, 0,
  0, 27792585285, 32373936709, 36795729765, 41390589797, 43790206789, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 41390589782, 43781747798, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45385663864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2299733078, 0, 2836603990, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2836604024
]⟩

private def group2_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901828194839, group2_pathWords61, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group2_pathWords61.checked 17901828194839 = true from checked_of_cells (cells := group2_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w6582, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w483, some w2598, some w7363,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, some w8601,
  none, none, none, some w6888, some w7858, none, some w7882, some w6131, some w16, some w176, none, none,
  none, none, some w1320, some w22, some w352, none, some w6487, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w159, some w23, none, some w7972, none, none, none, none, none, none, none, some w200,
  some w35, some w29189, none, none, none, none, none, none, none, none, some w234, some w5046,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17420, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24346, none, some w14804, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group2_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 700507972900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27181750833, 31761930801, 36344838801,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 43781748306, 0, 0, 0, 17807411475, 23211415971, 0,
  31763630355, 36344830371, 40926265875, 45507564051, 0, 0, 0, 0, 23211873060,
  27793174820, 32373936724, 0, 38976124500, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43781727591, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45385668216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985226897,
  2271560241, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2299733351, 0, 2836604263,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group2_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831602839, group2_pathWords62, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group2_pathWords62.checked 17901831602839 = true from checked_of_cells (cells := group2_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group2_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w1328, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, some w3699,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, some w30689,
  none, some w5897, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w32768,
  none, none, none, none, none, none, none, some w6, none, some w4656, none, none,
  none, none, none, none, none, none, some w8, some w794, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25856, some w1739, some w139, some w14, some w483, some w281, none,
  some w1905, some w141, none, none, some w1268, some w683, some w15, some w7873, none, some w5266, none, some w142,
  none, none, none, some w678, some w7858, some w8495, some w7882, none, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w7881, none, some w162, some w365, none, none, none, none,
  none, some w26847, some w21, none, some w282, some w6964, none, none, none, none, none, none,
  some w27295, some w23, some w28254, some w7972, none, none, none, none, none, none, none, some w27529,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1505, some w6180,
  none, none, none, none, none, none, none, none, none, some w29320, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w24016, none, none, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24120, none, none, some w3815, none, none, none, none,
  none, none, none, none, none, some w14803
]
private def group2_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519424145, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 298089322915, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444564349780,
  0, 581518922020, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 726173755510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700507637095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861492881, 13494548625, 18630613553, 23211909921, 27181750833, 32373953569, 0,
  41395058721, 45507564321, 0, 0, 13313205570, 18630611250, 23211909906, 27792586050, 0,
  36344932626, 0, 45507564306, 0, 0, 0, 18630611235, 23211415971, 27792581715,
  31763630355, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 31763108132, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27785271861, 32373936709, 0, 41390606181, 45385680741, 0, 0, 0,
  0, 0, 0, 32247489366, 36946650198, 38978988150, 43781727318, 0, 0,
  0, 0, 0, 0, 0, 34923492711, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384685176,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845648921, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985161361,
  0, 0, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022777686, 0, 0, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2836542823
]⟩

private def group2_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901831602967, group2_pathWords63, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group2_pathWords63.checked 17901831602967 = true from checked_of_cells (cells := group2_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch50 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group2_seed0, group2_seed1, group2_seed2, group2_seed3, group2_seed4, group2_seed5, group2_seed6, group2_seed7, group2_seed8, group2_seed9, group2_seed10, group2_seed11, group2_seed12, group2_seed13, group2_seed14, group2_seed15, group2_seed16, group2_seed17, group2_seed18, group2_seed19, group2_seed20, group2_seed21, group2_seed22, group2_seed23, group2_seed24, group2_seed25, group2_seed26, group2_seed27, group2_seed28, group2_seed29, group2_seed30, group2_seed31, group2_seed32, group2_seed33, group2_seed34, group2_seed35, group2_seed36, group2_seed37, group2_seed38, group2_seed39, group2_seed40, group2_seed41, group2_seed42, group2_seed43, group2_seed44, group2_seed45, group2_seed46, group2_seed47, group2_seed48, group2_seed49, group2_seed50, group2_seed51, group2_seed52, group2_seed53, group2_seed54, group2_seed55, group2_seed56, group2_seed57, group2_seed58, group2_seed59, group2_seed60, group2_seed61, group2_seed62, group2_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
