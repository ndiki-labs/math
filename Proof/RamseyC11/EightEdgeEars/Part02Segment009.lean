module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment008


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group17_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w10401, none, none, none, some w579, none, none, none, some w476,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w30730,
  none, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w15730,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, none, some w1343, none, none, none, some w3857,
  none, none, none, some w4984, none, some w2749, none, none, none, some w176, none, none,
  none, none, none, some w82, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w19148, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w2959, none, some w312,
  none, none, none, some w11202, none, none, none, some w2063, none, some w17384, none, none,
  none, some w4558, none, none, none, none, none, some w7782, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2383
]
private def group17_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444683932690, 0, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444683932180,
  0, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709762455670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 27793183762, 0,
  0, 0, 44400415506, 0, 0, 0, 17487526035, 0, 27793183251,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 44326688886, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413234, 0, 1737073426,
  0, 0, 0, 2775025970, 0, 0, 0, 1164413347, 0,
  1737073955, 0, 0, 0, 2844222755, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838631510
]⟩

private def group17_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144342671, group17_pathWords0, 2, [1, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords0.checked 19002144342671 = true from checked_of_cells (cells := group17_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, none, some w3989, some w363, some w3857,
  none, none, none, some w522, none, some w2749, some w424, none, some w16, some w176, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w159, some w23, none, some w19148, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 17807411619, 0, 27793183251,
  32374080019, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 44326688886, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144342679, group17_pathWords1, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords1.checked 19002144342679 = true from checked_of_cells (cells := group17_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w852,
  none, some w3566, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1601, some w281, some w3841,
  some w353, some w141, none, none, some w17, some w121, some w15, some w1600, none, some w3989, some w363, some w142,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 581526171940, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183521, 32373953569, 36345385761,
  40926290721, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793183506, 0,
  36345385746, 40926290706, 45507564306, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144342807, group17_pathWords2, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords2.checked 19002144342807 = true from checked_of_cells (cells := group17_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w4634, none, some w31379, some w1253, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, none, some w3841,
  some w353, some w3687, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w502, some w1325, some w5294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28328, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5204,
  none, none, none, some w2659, some w193, some w6421, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w3381, some w5226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group17_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444683932705, 0, 581469317425, 654817122865,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 0, 36345385761,
  40926290721, 44400415521, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39633299064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114081585, 0, 0, 0,
  2271585057, 2557891617, 2744677921, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2586912340, 2744677924, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group17_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144344599, group17_pathWords3, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords3.checked 19002144344599 = true from checked_of_cells (cells := group17_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w4634, some w59, some w31393, some w1380, some w117, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, none,
  some w145, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, some w3574,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, some w89, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w2492, some w987, some w3161, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w2491, some w7874, some w3160, some w3989, some w363, some w3857,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w3845, some w1325, some w165, none, none, none, none,
  none, some w191, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w5008, some w3406, none, some w7422, none, none, none, none, none, none, none, some w5022,
  some w3168, some w187, none, none, none, none, none, none, none, none, some w5038, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords4 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444683932705, 517983327265, 581491643425, 654818563105,
  702637560865, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 0,
  517985415460, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 24319058721, 27793183777, 32374088481, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 24319058706, 27792745794, 32374088466,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374080054, 36948943158, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36948943719, 41427276647, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41427285624, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144346647, group17_pathWords4, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords4.checked 19002144346647 = true from checked_of_cells (cells := group17_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w10401, none, some w549, none, some w579, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w30636,
  none, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w31520, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w121, none, some w1343, none, some w3989, none, some w3857,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, some w15420, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, some w4314, none, some w11202, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, some w6403, none, some w14782,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6061, none, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14785
]
private def group17_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444683932690, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436536373780,
  0, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 589389107830, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630611730, 0, 27793183762, 0,
  36345385746, 0, 44400415506, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 44400415508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 2271585042, 0, 2775025970, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 2271585044, 0, 2744676884, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301760598, 0, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772513400
]⟩

private def group17_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144408079, group17_pathWords5, 2, [1, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords5.checked 19002144408079 = true from checked_of_cells (cells := group17_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, none, some w3989, some w363, some w3857,
  none, none, none, some w2286, none, some w2886, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, some w284, none, none, none, none, none, none, none, none,
  some w222, some w23, some w5027, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w24568, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24567, some w427, none, none, none, none, none, none, none, none,
  none, some w25303
]
private def group17_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 18699809299, 0, 27289743891,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40921807446, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2477090596, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2477081208,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2774999353
]⟩

private def group17_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144408087, group17_pathWords6, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group17_pathWords6.checked 19002144408087 = true from checked_of_cells (cells := group17_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2248, none, some w2388, none, some w2446,
  none, some w3687, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, some w502, none, some w5294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w523, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9970,
  none, some w149, none, some w2659, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, some w3808, none, some w11199,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14786
]
private def group17_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809569, 0, 27289744161, 0, 36949095201,
  0, 44400415521, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 36345360676, 0, 44400415524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738097, 0, 1737073441, 0,
  2271585057, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 2271585060, 0, 2775003428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772571000
]⟩

private def group17_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144473623, group17_pathWords7, 2, [0, 3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords7.checked 19002144473623 = true from checked_of_cells (cells := group17_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w31521, none, some w117, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w31335, some w2095, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w150, none, none, some w1216, none, some w27685,
  none, some w29504, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1321, none, some w13052, none, some w92, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, none, some w7422, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12455, none,
  none, some w9112, none, some w9131, none, some w7819, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17356, none, some w1223,
  none, some w14788, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2435
]
private def group17_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 589389263905, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929165910, 654783363670, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15442793505, 0, 0, 27186991905, 0, 36311831329,
  0, 44366861089, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27793183779,
  0, 36949095459, 0, 45507564579, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978744353, 0, 0, 1732616993, 0,
  2269487905, 0, 2744677409, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699187107, 0, 2271560211, 0, 2775007763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570104
]⟩

private def group17_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144604695, group17_pathWords8, 2, [0, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords8.checked 19002144604695 = true from checked_of_cells (cells := group17_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w303, none, some w3989, some w363, some w3857,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, some w5004, some w27714, some w4367, some w29528, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w13217, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, some w24283, none, some w25319,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group17_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 31770358052, 36333760804, 40925540644, 44418281764, 0, 0, 0, 0,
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
  0, 1737044260, 0, 2270834980, 0, 2776142628, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group17_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002144866839, group17_pathWords9, 3, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords9.checked 19002144866839 = true from checked_of_cells (cells := group17_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w30690, none, none, some w443, some w3011, none, none,
  some w26, some w2, none, some w10401, some w624, none, some w527, some w579, none, none, none, some w30184,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, some w19488,
  some w30948, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w31785, some w15730,
  none, none, none, none, none, none, none, some w39, none, some w3009, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w11534, some w10338, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w13148, some w5043, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w19158, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782, none, none, some w4120, some w17836,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165, some w2383, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25309
]
private def group17_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444566447425, 0, 0, 662272697665,
  726697207105, 0, 0, 251665994770, 298089816850, 0, 444683932690, 508216715650, 0,
  662251595650, 702637560850, 0, 0, 0, 279851719315, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444563954260,
  508319859220, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 634132703350, 709762455670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 702631986535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 41429729812, 44400386836, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41427216502, 43914499158, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400386361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500, 0, 0, 2468902484, 2775024148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270, 2838631510, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2775024185
]⟩

private def group17_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002148536847, group17_pathWords10, 2, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords10.checked 19002148536847 = true from checked_of_cells (cells := group17_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, some w143, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w19488,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, none, some w3989, some w363, some w3857,
  none, none, none, some w26134, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w28329, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w19158, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 508218087985, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563954260,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 17858714259, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39633299574, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400386361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002148536855, group17_pathWords11, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords11.checked 19002148536855 = true from checked_of_cells (cells := group17_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  some w384, some w3566, some w210, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, some w3574,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w7329, some w4342, some w3841,
  some w4007, some w3687, none, none, some w17, some w121, some w15, some w7874, some w4785, some w3989, some w4819, some w3857,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w5252, some w5004, some w502, some w11535, some w5586, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w7409, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6844, none, none, some w193, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group17_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 581526171940, 662875681060, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27786892321, 31770379041, 36345385761,
  41429730081, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 31770379026,
  36345385746, 41429730066, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27289727268, 31770358052, 36345360676, 41429730084, 44400390436, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41427286134, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1705607969, 0,
  0, 2557891617, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group17_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002152731159, group17_pathWords12, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords12.checked 19002152731159 = true from checked_of_cells (cells := group17_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w30078, some w1, some w30252, none, some w30707, some w132, none, some w31786, some w117, none, none,
  none, some w30251, none, some w30706, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w32687, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w4776, some w1108, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w5809, some w1157, some w3989, some w363, some w3857,
  none, none, none, none, none, some w5808, some w424, none, some w16, some w5587, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w7937, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w29517, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w6419, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords13 : PathTable 10 := ⟨#[
  0, 156890409265, 251665994785, 311223292705, 0, 444602159905, 508224447265, 0, 634135217185,
  702637560865, 0, 0, 0, 311223292690, 0, 444602159890, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 710406316345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27787633441, 31764026145, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27787633426, 31764026130,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27289731603,
  32374080019, 0, 40926265875, 44400394771, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40871475798, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400394809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002161119767, group17_pathWords13, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords13.checked 19002161119767 = true from checked_of_cells (cells := group17_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w30724,
  some w112, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w26872, some w275, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w26871, some w289, some w3989, some w363, some w3857,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w3657, some w1705, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, some w2894, some w1069, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5208, none, none, some w7804, some w25321,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group17_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444624089380,
  508292641060, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27789005601, 31768290081, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27789005586, 31768290066,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27788980516, 31768260900, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 39479171190, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703489828, 0, 0, 2556047652, 2777231652, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group17_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002177896983, group17_pathWords14, 3, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords14.checked 19002177896983 = true from checked_of_cells (cells := group17_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, some w30959, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, none,
  some w31060, some w3566, some w122, some w3575, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, some w247, some w32675, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5004, some w27628, some w3543, some w29523, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7263, some w14621, some w10031, some w25314,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group17_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 509108442145, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517101662500, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 709778184295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31770358052, 36065325348, 40908763428, 44401504548, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988702500, 2254057764, 2556797732, 2775094052, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group17_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002211451415, group17_pathWords15, 2, [3, 6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords15.checked 19002211451415 = true from checked_of_cells (cells := group17_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, none, none, some w464, none, none,
  some w26, some w2, none, some w10401, none, some w453, none, some w579, none, none, none, some w3551,
  none, some w731, none, some w279, none, some w56, none, none, none, none, some w27, some w2157,
  none, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w5095,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w613, some w121, none, none, none, some w3989, none, some w3857,
  none, none, none, some w134, none, none, none, some w3404, none, some w3070, none, none,
  none, none, none, none, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14465, some w2959, none, none,
  none, some w4314, none, some w11202, none, none, none, some w6384, none, none, none, some w1295,
  none, some w12686, none, none, none, none, none, none, none, some w6403, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group17_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444683932690, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  0, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15442793490, 18630611730, 0, 0, 0,
  36345385746, 0, 44400415506, 0, 0, 0, 18630611475, 0, 0,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 978745490, 1164413234, 0, 0,
  0, 2271585042, 0, 2775025970, 0, 0, 0, 1164413219, 0,
  0, 0, 2271559971, 0, 2775025955, 0, 0, 0, 0,
  0, 0, 0, 2271585044, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group17_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002681213455, group17_pathWords16, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords16.checked 19002681213455 = true from checked_of_cells (cells := group17_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, none, some w3989, some w363, some w3857,
  none, none, none, some w134, none, some w1321, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w2659, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, none, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group17_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 18630611475, 0, 27793183779,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2271585057, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 0, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group17_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19002681213463, group17_pathWords17, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group17_pathWords17.checked 19002681213463 = true from checked_of_cells (cells := group17_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w109,
  none, some w2558, some w122, some w4432, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w987, some w4347, some w9292,
  some w353, some w41, none, none, some w17, some w10122, some w15, some w9238, some w4346, some w903, some w363, none,
  none, none, none, some w3651, some w280, some w4778, some w424, some w10217, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w502, some w1325, some w7421, none, none, none, none,
  none, some w146, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w7969, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6388,
  none, some w1917, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14763
]
private def group17_pathWords18 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581517261460, 654820651300, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27793183777, 32367813409, 36345386017,
  40926290721, 45507564577, 0, 0, 15729124674, 19737762354, 23211909906, 27792792114, 32367813394,
  36344994354, 40926290706, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  32374080019, 36345386019, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36345360676, 40926290724, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200199, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610017, 0, 1699324705, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737084534
]⟩

private def group17_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218084503, group17_pathWords18, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords18.checked 19003218084503 = true from checked_of_cells (cells := group17_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w2776, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w852,
  none, none, some w122, some w67, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w32672,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1665, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2877, some w4136, some w2804, some w14, some w3154, some w4347, some w9292,
  some w353, some w141, none, none, some w17, some w2879, some w15, some w3271, some w4346, some w903, some w363, some w142,
  none, none, none, none, some w280, some w1321, some w424, some w10217, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2021, some w502, some w162, some w365, none, none, none, none,
  none, some w3394, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w3835, some w23, none, some w918, none, none, none, none, none, none, none, some w3667,
  some w35, some w3415, none, none, none, none, none, none, none, none, some w4169, some w6528,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9975,
  none, some w1917, none, none, none, some w2437, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w10070,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8451
]
private def group17_pathWords19 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  701530412065, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690936100,
  0, 0, 654820651300, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709494085750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958036600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823544625, 14335644705, 19737760545, 23211909921, 27792790305, 32367813409, 36345386017,
  40926290721, 45507564321, 0, 0, 15729124674, 19737760530, 23211909906, 27792790290, 32367813394,
  36344994354, 40926290706, 45507564306, 0, 0, 0, 0, 23211885075, 27793183779,
  32374080019, 36345386019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374075684, 36345360676, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792777525, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32367579990, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36844942695, 41390589287, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 39763269240, 45435016824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1233610033, 0, 1699324705, 0,
  0, 0, 2844222769, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2740353172, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2839679830
]⟩

private def group17_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218084631, group17_pathWords19, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords19.checked 19003218084631 = true from checked_of_cells (cells := group17_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w517, none, some w602, none, some w70, none, none, none, none,
  some w26, some w516, none, some w601, none, some w69, none, some w50, none, none, none, none,
  none, some w731, none, some w5616, none, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32683, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w25912, none, none, some w1343, none, some w12991, none, some w88,
  none, none, none, none, none, some w3656, none, some w3538, none, some w3688, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23456, none, none, some w3376,
  none, some w12579, none, some w3648, none, none, none, none, none, some w17380, none, some w1295,
  none, some w25568, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w17828, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14785
]
private def group17_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  0, 0, 0, 251665994770, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  581526176035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 710399956120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13230560882, 0, 0, 27793183762, 0,
  36345386002, 0, 45507564562, 0, 0, 0, 0, 0, 27189080595,
  0, 36848431635, 0, 45438366227, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982799986, 0, 0, 1699324690,
  0, 2303042322, 0, 2736019058, 0, 0, 0, 0, 0,
  1737048355, 0, 2271559971, 0, 2839897891, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2772513398, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772513400
]⟩

private def group17_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218149903, group17_pathWords20, 2, [1, 2, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords20.checked 19003218149903 = true from checked_of_cells (cells := group17_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w30634,
  none, some w97, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25846, some w4327, some w26303, some w14, some w987, some w4347, some w9292,
  some w353, some w41, none, none, some w17, some w10122, some w15, some w9238, some w4346, some w903, some w363, none,
  none, none, none, some w26302, some w280, some w3656, some w424, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w5582, none, none, none, none, none, none, none, some w27956,
  some w35, none, none, none, none, none, none, none, none, none, some w28362, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12523, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group17_pathWords21 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436527593620,
  0, 591146415700, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10612922929, 15724799777, 19769225777, 23211909921, 27793183777, 32367813409, 36345386017,
  40926290721, 45507564577, 0, 0, 15729124674, 19737762354, 23211909906, 27792792114, 32367813394,
  36344994354, 40926290706, 0, 0, 0, 0, 19769225747, 23211885075, 27189080595,
  32374080019, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36848677159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39823020664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737048595, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group17_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218149911, group17_pathWords21, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords21.checked 19003218149911 = true from checked_of_cells (cells := group17_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w31323, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w32684, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25814, some w3820, some w26305, some w14, some w1790, some w4347, some w1765,
  some w353, some w1772, none, none, some w17, some w26304, some w15, some w1762, some w4346, some w1743, some w363, some w1748,
  none, none, none, none, some w280, some w1321, some w424, some w10217, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w29513, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12523, none, some w1223,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group17_pathWords22 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580645067350, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 710400877720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9825511217, 14908281889, 19769226017, 23211909921, 27189080865, 32367813409, 36848431905,
  40926290721, 45438366497, 0, 0, 15729124674, 19769226002, 23211909906, 27189080850, 32367813394,
  36848431890, 40926290706, 45438366482, 0, 0, 0, 0, 23211885075, 27793183779,
  32374080019, 36345386019, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44400054857, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737048595, 0, 2271560211, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group17_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003218215447, group17_pathWords22, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords22.checked 19003218215447 = true from checked_of_cells (cells := group17_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, some w1228, some w602, some w132, some w70, some w19734, some w11, none, none,
  none, some w516, some w1227, some w601, some w131, some w69, some w19733, none, none, none, none, none,
  none, some w63, some w4025, some w945, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w14, some w4776, some w4347, some w9292,
  some w353, some w41, none, none, some w17, some w5800, some w15, some w5809, some w4346, some w903, some w363, none,
  none, none, none, none, some w280, some w5808, some w424, some w10217, some w16, some w5587, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w7937, some w918, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6849, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group17_pathWords23 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 371385279265, 444684673825, 508224447265, 581519909665, 637926744865,
  728121033265, 0, 0, 0, 315804197650, 371385279250, 444684673810, 508224447250, 581519909650,
  637926744850, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  581526176275, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211909921, 27787633441, 32367813409, 36345386017,
  40926290721, 45507564577, 0, 0, 15729124674, 19451454226, 23211909906, 27787633426, 32367813394,
  36344994354, 40926290706, 0, 0, 0, 0, 0, 23211885075, 27289731603,
  32374080019, 36345386019, 40926265875, 44400394771, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40871475798, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2017829665,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group17_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003234861591, group17_pathWords23, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords23.checked 19003234861591 = true from checked_of_cells (cells := group17_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w11, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w31419, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w987, some w4347, some w9292,
  some w353, some w41, none, none, some w17, some w10122, some w15, some w9238, some w4346, some w903, some w363, none,
  none, none, none, some w134, some w280, some w1321, some w424, some w1574, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w6123, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w10018, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, none, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group17_pathWords24 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 581525770900, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27793183777, 32367813409, 36345386017,
  40926290721, 45507564577, 0, 0, 15729124674, 19737762354, 23211909906, 27792792114, 32367813394,
  36344994354, 40926290706, 0, 0, 0, 0, 18630611475, 23211885075, 27793183779,
  32374080019, 36344992275, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32365427284, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
  2303042337, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 0, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group17_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19003754955287, group17_pathWords24, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords24.checked 19003754955287 = true from checked_of_cells (cells := group17_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w1677, some w1, some w517, none, some w602, none, some w70, none, some w117, none, none,
  none, some w516, none, some w601, none, some w69, none, none, none, none, none, none,
  none, some w63, none, some w945, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w4347, some w1323,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w9238, some w4346, some w1333, some w363, some w3857,
  none, none, none, none, some w280, some w1321, some w424, some w10217, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w10018, none, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group17_pathWords25 : PathTable 10 := ⟨#[
  0, 157176715825, 251665994785, 315804197665, 0, 444684673825, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 315804197650, 0, 444684673810, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581526176275, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32367813409, 36344992545,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792792114, 32367813394,
  36344992530, 40926290706, 44400415506, 0, 0, 0, 0, 23211885075, 27793183779,
  32374080019, 36345386019, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2303042337, 0, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group17_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19004291826199, group17_pathWords25, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords25.checked 19004291826199 = true from checked_of_cells (cells := group17_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w3565, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w72, some w172, some w122, some w3730, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25832, some w26055, some w3822, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w3387, some w2667, some w368, some w424, some w6130, some w16, some w29529, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, some w6961, none, none, none, none,
  none, some w87, some w21, some w5013, some w6149, some w6512, none, none, none, none, none, none,
  some w27365, some w23, none, some w1377, none, none, none, none, none, none, none, some w27982,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w28399, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6385,
  none, none, none, none, none, some w25324, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25325
]
private def group17_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 581469313585, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  517982987860, 581525188900, 654820651300, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10326989361, 15663134241, 18699810337, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 18681913875, 24319058451, 27792851475,
  32374080019, 36341832099, 40926265875, 44451717651, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627541, 40926057381, 43774277781, 0, 0, 0,
  0, 0, 0, 32369160486, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36870230631, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 40167876216, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167619617, 0, 0, 0,
  0, 0, 2778232353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2778232356
]⟩

private def group17_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365570071, group17_pathWords26, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords26.checked 19005365570071 = true from checked_of_cells (cells := group17_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w632, some w1, some w241, none, some w231, some w59, some w4029, some w1380, some w4435, none, none,
  none, some w240, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w125, some w1983,
  some w145, some w172, some w122, some w32692, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w225, none, none, some w301,
  none, none, none, none, none, none, none, some w331, none, none, none, none,
  none, none, none, none, none, none, some w567, some w2928, none, none, none, none,
  none, none, none, none, none, some w909, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w2492, some w2748, some w3161, some w350,
  some w353, some w19161, none, none, some w17, some w2878, some w2491, some w2807, some w3160, some w360, some w363, some w19160,
  none, none, none, none, none, some w368, some w424, none, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w3845, some w1325, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w3406, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w3168, some w4386, none, none, none, none, none, none, none, none, some w5279, some w2990,
  none, none, none, none, none, none, none, none, none, some w5293, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9174
]
private def group17_pathWords27 : PathTable 10 := ⟨#[
  0, 156138763825, 251665994785, 299196965665, 0, 444690940465, 517983327265, 581492626465, 654818563105,
  701816722465, 0, 0, 0, 299196965650, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 389104939300, 444686020900,
  517985415460, 581525188900, 654820651300, 711227486500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517985280310, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591183090535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662836426360, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709778171785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 24319058721, 27792876321, 32374088481, 36345324321,
  40926290721, 44451717921, 0, 0, 15729124674, 18681914130, 24319058706, 27792876306, 32374088466,
  36345324306, 40926290706, 44451717906, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36949078308, 40926290724, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36948943158, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41427276647, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 44361135736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361279369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2840863030
]⟩

private def group17_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365572119, group17_pathWords27, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords27.checked 19005365572119 = true from checked_of_cells (cells := group17_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w788, none, some w549, none, some w50, none, none, none, none,
  none, some w731, none, none, none, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w7477, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6443, some w14, some w2748, none, some w350,
  some w353, some w8606, none, none, some w11248, some w51, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w2286, some w767, some w2886, some w2169, some w2760, some w123, some w93, none, none,
  none, none, some w12843, some w82, some w6920, some w997, some w13151, some w6183, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10246,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w9363, some w5871,
  none, none, none, none, none, none, none, none, none, some w10337, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3646, none, some w14654, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group17_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 444690940195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18699809329, 23211909921, 27792876321, 0, 36345324321,
  40926290721, 43796436289, 0, 0, 13226383474, 18630613554, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 18699809299, 22567946659, 27289743891,
  32374079779, 36949094931, 40926265635, 45507564563, 0, 0, 0, 0, 24319042324,
  27793175060, 32369160724, 36345360916, 41429705492, 45456237332, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36948939559, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 45453750904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360214409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180, 0, 2304389652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group17_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365633551, group17_pathWords28, 3, [3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords28.checked 19005365633551 = true from checked_of_cells (cells := group17_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6443, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w2286, none, some w368, some w424, some w2760, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, some w7417, none, none, none, none,
  none, some w87, some w21, some w284, none, none, none, none, none, none, none, none,
  some w96, some w23, some w5027, some w6171, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6839,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group17_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699809329, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 18699809299, 0, 27792851475,
  32374080019, 36949094931, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 43774347604, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40921807446, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738081, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group17_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365633559, group17_pathWords29, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords29.checked 19005365633559 = true from checked_of_cells (cells := group17_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, none, none, some w368, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w3392, some w4350, some w2812, some w4006, some w2901, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w4005, some w2681,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, some w4543, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, some w17558, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group17_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27271835940, 32369160484, 36866306340, 41429709092, 45456240932, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  2304144161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 2304389412, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group17_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365699095, group17_pathWords30, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords30.checked 19005365699095 = true from checked_of_cells (cells := group17_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4409, some w2095, some w3729,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w4864, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25795, some w6091, some w26249, some w202, some w2748, some w1466, some w4589,
  some w4805, some w41, none, none, some w17, some w26248, some w203, some w2807, none, some w4588, some w5029, none,
  none, none, none, none, some w6104, some w368, some w424, some w5832, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, some w7967, none, none, none, none, none, none,
  some w96, some w23, some w11482, some w7420, none, none, none, none, none, none, none, some w27981,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w28398, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group17_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 654783363670, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386338200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790118449, 15725917217, 19202941729, 22675039009, 27792876321, 32374080049, 36311769889,
  40924193569, 45507564577, 0, 0, 15729124674, 19202941714, 22675038994, 27792876306, 0,
  36311769874, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27792851475,
  32374080019, 36866310675, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 43774146709, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923970134, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36870230599, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 40167875704, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group17_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005365830167, group17_pathWords31, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords31.checked 19005365830167 = true from checked_of_cells (cells := group17_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w143, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w11262, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w6094, none, some w368, some w424, none, some w16, some w5049, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w28400, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w7971, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684
]
private def group17_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 508218087985, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 17858714161, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 17858714019, 0, 27792851475,
  32374080019, 0, 40926265875, 45456261651, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40167876726, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940
]⟩

private def group17_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005369762327, group17_pathWords32, 3, [0, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords32.checked 19005369762327 = true from checked_of_cells (cells := group17_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w384, some w172, some w210, some w2056, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w690, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, some w2748, none, none,
  some w4007, some w2302, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5252, none, none, some w3285, some w5586, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4172, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w6844, none, none, some w10026, some w6077, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14543, none, none, some w14677, some w25322,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6422
]
private def group17_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  508326064420, 581525188900, 662875681060, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 27792876321, 0, 0,
  41429730081, 45456261921, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27289727268, 0, 0, 40105423140, 44400390436, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1705607969, 0,
  0, 2506588961, 2775024417, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704472868, 0, 0, 2506588964, 2778214692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2772571017
]⟩

private def group17_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005373956631, group17_pathWords33, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords33.checked 19005373956631 = true from checked_of_cells (cells := group17_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, none, some w2554, some w132, none, some w6218, some w11, none, none,
  none, some w2355, none, some w2553, some w131, none, none, none, none, none, none, none,
  none, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w31812, some w301,
  none, none, none, none, none, none, none, some w6, some w4420, some w4207, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5232, none, none, some w4776, some w3834, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w368, some w424, none, none, some w5587, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w6170, none, none, none, none, none, none, none, none,
  none, some w6517, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23444, none,
  none, some w149, some w6849, none, none, some w12685, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23851, some w10006, none,
  none, some w25323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12546, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group17_pathWords34 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 0, 444602098465, 508224447265, 0, 662875685425,
  728121033265, 0, 0, 0, 311223231250, 0, 444602098450, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 642686011510, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15659926561, 0, 0, 27787633441, 32285238049, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 0, 0, 44400394771, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978945057, 0, 0, 1737073441, 2017829665,
  0, 0, 2775024673, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1704477203, 2023047699, 0, 0, 2778219027, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017606230, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group17_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005382345239, group17_pathWords34, 2, [0, 2, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords34.checked 19005382345239 = true from checked_of_cells (cells := group17_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w3429, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w2690, none, none, some w0, none, none, none, none, some w7, some w1983,
  some w30965, some w172, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, some w247, some w3728, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w2748, some w27245, some w350,
  some w353, some w41, none, none, some w17, some w349, some w15, some w2807, some w27244, some w360, some w363, none,
  none, none, none, none, none, some w368, some w5254, none, some w16, some w392, none, none,
  none, none, some w510, some w26969, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w8605, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6398, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group17_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 509115449905, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 509115449875,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  509110530340, 581525188900, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386220135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27792876321, 31819408161, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 27792876306, 31819408146,
  36345324306, 40926290706, 0, 0, 0, 0, 0, 0, 27792851475,
  31819383315, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  28074193188, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793094759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019926817,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group17_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005432676887, group17_pathWords35, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords35.checked 19005432676887 = true from checked_of_cells (cells := group17_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w172, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w291, some w14, some w2748, some w1466, some w350,
  some w353, some w41, none, none, some w17, some w51, some w15, some w2807, none, some w360, some w363, none,
  none, none, none, some w134, none, some w368, some w424, some w3404, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w4350, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, none, none, some w7288, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w10061
]
private def group17_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581525188900, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 18630611505, 23211909921, 27792876321, 32374080049, 36345324321,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792876306, 0,
  36345324306, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  32374080019, 36345385491, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32369160484, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  0, 0, 2775025953, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735904886
]⟩

private def group17_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19005902438935, group17_pathWords36, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group17_pathWords36.checked 19005902438935 = true from checked_of_cells (cells := group17_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w1983,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2748, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w2807, none, some w3989, some w363, some w3857,
  none, none, none, none, none, some w368, some w424, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w2336, some w1325, some w5294, none, none, none, none,
  none, some w191, some w21, none, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, some w149, none, none, none, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2426, none, none, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group17_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444686020900,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792876321, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792876306, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27792851475,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345295140, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044260, 0, 0, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group17_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19006439309847, group17_pathWords37, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords37.checked 19006439309847 = true from checked_of_cells (cells := group17_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, some w19583, some w1457, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, some w19582, some w9451, some w3719, some w50, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w27, none,
  some w9440, none, some w550, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w51, some w15, some w1343, some w4154, some w10221, some w363, some w88,
  none, none, none, none, none, some w1354, some w297, some w12995, some w16, some w93, none, none,
  none, none, some w201, some w82, some w18492, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17628
]
private def group17_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 517918569025, 581593023025, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 517918568770, 581593022770,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517918568980, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793183762, 32369910546,
  36349563922, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183763,
  32369885715, 36349563923, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32369910548, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493460
]⟩

private def group17_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535327, group17_pathWords38, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords38.checked 19009660535327 = true from checked_of_cells (cells := group17_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, none, none, none,
  some w26, some w2, none, some w788, none, some w9451, none, some w50, none, none, none, some w476,
  none, some w731, none, some w11709, none, some w56, none, none, none, none, some w27, some w5064,
  some w9440, some w31445, some w550, some w580, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w11337, some w3983, some w27807,
  some w353, some w1037, none, none, none, some w51, some w15, some w1343, some w4154, some w10221, some w363, some w88,
  none, none, none, none, none, some w2749, some w1817, some w11419, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8516, some w997, some w1116, some w920, none, none, none, none,
  none, some w146, some w1402, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w3855, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w4314, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379
]
private def group17_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581593022770,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 444690940195, 0,
  581593022755, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690932500,
  517918568980, 581593015060, 654820651540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793183281, 32369910561, 36349563441,
  40926290721, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32369910546,
  36349563922, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27793183251,
  32369885475, 36349563411, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32369877780, 36345360916, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837069637, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271585042, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276
]⟩

private def group17_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660535439, group17_pathWords39, 3, [1, 3, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords39.checked 19009660535439 = true from checked_of_cells (cells := group17_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w30778, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w788, none, some w9451, none, some w50, none, none, none, some w30181,
  none, some w731, none, some w11709, none, some w56, none, none, none, none, some w27, some w6193,
  some w9440, some w6209, some w550, some w32690, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w7477, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, some w997, none, some w29524, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17394, none, some w11129, none, some w12683,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w17828, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14785
]
private def group17_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 453238826305, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581593022770,
  0, 728121033010, 0, 0, 0, 279836190115, 0, 444690940195, 0,
  581593022755, 0, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  517918568980, 591185519380, 654820651540, 710440067860, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 0, 44402504212, 0, 0, 0, 0,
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
  0, 1770464020, 0, 2305237780, 0, 2774999828, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2772513398, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772513400
]⟩

private def group17_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660600847, group17_pathWords40, 2, [3, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords40.checked 19009660600847 = true from checked_of_cells (cells := group17_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w30781, none, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, some w3184,
  some w513, some w3087, some w122, some w32691, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w9270, some w502, none, some w29527, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w523, none, none, none, none, none, none, none, some w2981,
  none, some w2992, none, none, none, none, none, none, none, none, none, some w4829,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23936, some w3807, some w11130, none, some w11199,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23956, some w1372, none, some w9167, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w14786
]
private def group17_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 453240312865, 0, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  517918568740, 591185522980, 654820651300, 710440071460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 32369910564, 36345360676, 0, 44402504484, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 0, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1770467620, 1985622308, 2305241380, 0, 2775003428, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1931762326, 2268144726, 0, 2772570998, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772571000
]⟩

private def group17_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009660666391, group17_pathWords41, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords41.checked 19009660666391 = true from checked_of_cells (cells := group17_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, some w19578, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, some w19577, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w3983, some w7368,
  some w353, some w41, none, none, some w17, some w349, some w15, none, some w4154, none, some w363, none,
  none, none, none, none, none, some w3275, some w297, some w18574, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6398, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group17_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 517168513585, 581593023025, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 517168513555,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32369910561, 36349563937,
  40926290721, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32369910546,
  0, 40926290706, 0, 0, 0, 0, 0, 0, 28079112723,
  32369885715, 36132176403, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2019926817,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group17_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19009727644183, group17_pathWords42, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords42.checked 19009727644183 = true from checked_of_cells (cells := group17_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w6196, none, some w31428, none, some w464, none, none,
  some w26, some w2, none, some w788, none, some w9451, none, some w50, none, none, none, some w3551,
  none, some w731, none, some w11709, none, some w56, none, none, none, none, some w27, some w2157,
  some w9440, some w4645, some w550, some w4660, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w5095,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w950, some w51, none, none, none, some w10221, none, some w88,
  none, none, none, some w134, none, none, none, some w3404, none, some w3070, none, none,
  none, none, none, none, none, some w997, none, some w7423, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, some w2109, none, none,
  none, some w4314, none, some w3649, none, none, none, some w6384, none, none, none, some w1295,
  none, some w7828, none, none, none, none, none, none, none, some w17520, none, some w25316,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group17_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444682446145, 0, 581584528705, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581593022770,
  0, 728121033010, 0, 0, 0, 279869613475, 0, 444690940195, 0,
  581593022755, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444682287700,
  517918568980, 581526168340, 654820651540, 710406644500, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709763438710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 0, 0, 0,
  36349563922, 0, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  0, 36345385491, 0, 44400415251, 0, 0, 0, 0, 0,
  0, 0, 36345360916, 0, 44400415252, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 0, 0,
  0, 2271585042, 0, 2841985330, 0, 0, 0, 1164413219, 0,
  0, 0, 2271559971, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 2271814420, 0, 2775130900, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group17_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19010197406223, group17_pathWords43, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords43.checked 19010197406223 = true from checked_of_cells (cells := group17_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, some w31429, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w987, some w3983, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, some w4154, some w3989, some w363, some w3857,
  none, none, none, none, none, some w1321, some w297, some w11420, some w16, some w92, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w1325, some w5294, none, none, none, none,
  none, some w191, some w532, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8414, some w10027, some w25317,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group17_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 581586015265, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793183777, 32369910561, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 32369910546,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27793183779,
  32369885715, 36349563939, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818020, 2522493220, 2775134500, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group17_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19010734277143, group17_pathWords44, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group17_pathWords44.checked 19010734277143 = true from checked_of_cells (cells := group17_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w231, none, some w19675, some w3720, some w11, none, none,
  some w26, some w2, some w285, some w788, none, some w19674, some w3719, some w50, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w1466, some w3993,
  some w353, some w41, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w3992, some w363, some w88,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4314, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group17_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690940465, 0, 590396142145, 654820651585,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690940210, 0, 590396141890,
  654820651330, 728121033010, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271585042, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group17_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250469919, group17_pathWords45, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords45.checked 19018250469919 = true from checked_of_cells (cells := group17_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w120, none, some w31573, some w423, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w15049, some w1260, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w15048, some w1259, some w988, some w85, some w1015,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group17_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690940705, 0, 590396142625, 654820652065,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810677537, 32374080289, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27810677522, 32374080274,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group17_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250469943, group17_pathWords46, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords46.checked 19018250469943 = true from checked_of_cells (cells := group17_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w231, none, some w31566, some w1253, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w310,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, none, none, some w3992, some w363, none,
  none, none, none, some w26224, some w2667, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, some w6149, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2659, some w14681, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group17_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690940465, 0, 590392613425, 654817122865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 299196965395, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 18699739667, 24319058451, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 40926057381, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271585057, 2540020513, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group17_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250471959, group17_pathWords47, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords47.checked 19018250471959 = true from checked_of_cells (cells := group17_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w488, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w3827, some w26787, none, some w502, some w4006, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23857, none, some w2659, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14786
]
private def group17_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 15728006177, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 24319045924,
  27289661732, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1705603873, 0,
  2271585057, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772571000
]⟩

private def group17_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250600983, group17_pathWords48, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group17_pathWords48.checked 19018250600983 = true from checked_of_cells (cells := group17_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w2699, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, some w63, none, some w572, none, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w1466, some w28013,
  some w4805, some w41, none, none, some w17, some w377, some w203, some w2494, none, some w28012, some w5029, none,
  none, none, none, none, some w6104, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, some w896, none, none, none, none, none, none, none,
  some w693, some w23, some w28422, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12455, none,
  none, none, none, some w9131, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w14788, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group17_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591185527345, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  591185527315, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 32374080049, 36897661729,
  40924193569, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36897661714, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40603040342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 978744353, 0, 0, 0, 0,
  2269487905, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2775007763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group17_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018250732055, group17_pathWords49, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords49.checked 19018250732055 = true from checked_of_cells (cells := group17_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, some w19515, some w3429, some w19626, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, some w19514, some w2690, some w19625, none, some w0, none, none, none, none, some w2609, none,
  some w19606, some w2912, some w122, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w18375, some w15136, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w4141, none, some w15135, some w3992, some w363, none,
  none, none, none, none, none, some w4337, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w3278, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2659, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group17_pathWords50 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 448717472305, 509115449905, 577566491185, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 448717472275, 509115449875,
  577566491155, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  521945100580, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044842017, 32621568801, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32621568786,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 32318828836, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271585057, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group17_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018317578775, group17_pathWords50, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords50.checked 19018317578775 = true from checked_of_cells (cells := group17_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w2157,
  none, some w2912, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w488, some w369, some w14, some w987, some w1466, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, none, none, some w3992, some w363, none,
  none, none, none, some w134, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w6123, some w502, some w5023, some w474, none, none, none, none,
  none, some w638, some w21, some w649, none, some w588, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, some w17636, some w7822,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24535, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group17_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 590396141860, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36899758866, 40926290706, 0, 0, 0, 0, 18630611475, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365427284, 36345360676, 40640327972, 43798525524, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 2540020516, 2775025956, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2453296760,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group17_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19018787340823, group17_pathWords51, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords51.checked 19018787340823 = true from checked_of_cells (cells := group17_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w26908, some w8513, some w3841,
  some w353, some w3687, none, none, some w17, some w121, some w15, some w7874, none, some w3989, some w363, some w3857,
  none, none, none, none, none, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w5004, some w502, some w5023, some w29522, none, none, none, none,
  none, some w191, some w21, some w649, none, none, none, none, none, none, none, none,
  some w222, some w3537, none, some w7422, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, some w17636, some w25313,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group17_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27803669537, 32367072289, 36345385761,
  40926290721, 44400415521, 0, 0, 15729124674, 18630611730, 23211909906, 27792745794, 0,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 0, 0, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 31770358052, 36345360676, 40640327972, 44400455972, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36393002070, 0, 44361291894, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 2540020516, 2775028516, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group17_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19019324211735, group17_pathWords52, 3, [3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords52.checked 19019324211735 = true from checked_of_cells (cells := group17_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w1457, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, some w219, none, some w0, none, none, none, none, some w7, none,
  some w513, some w2912, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2096, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w3983, some w3993,
  some w353, some w41, none, none, some w17, some w377, some w15, none, some w4154, some w3992, some w363, none,
  none, none, none, none, none, some w4337, some w297, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w27448, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w532, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, none, some w2659, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group17_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 581593023025, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  581593022995, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386208120, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32369910561, 36899758881,
  40926290721, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32369910546,
  36899758866, 40926290706, 0, 0, 0, 0, 0, 0, 27810677267,
  32369885715, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32587264292, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 31837065797, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 0,
  2271585057, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group17_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19026840404503, group17_pathWords53, 3, [0, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group17_pathWords53.checked 19026840404503 = true from checked_of_cells (cells := group17_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w788, none, none, some w8059, some w50, none, none, none, some w25,
  some w1589, some w731, none, none, some w13408, some w56, none, none, none, none, some w27, none,
  some w401, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w7310, some w15, some w1343, some w1920, some w11406, some w363, some w88,
  none, none, none, some w7851, some w111, some w1354, some w2169, some w18607, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, some w18890, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12460, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6072
]
private def group17_pathWords54 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690940210, 0, 0,
  654816074290, 728121033010, 0, 0, 0, 298089816595, 361154255395, 444690940195, 0,
  0, 654816074275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 18699810322, 23211909906, 27793183762, 32374079794,
  36340783666, 40926290706, 45507564562, 0, 0, 0, 18699810323, 23211909651, 27793183763,
  32374079779, 36340783651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 40925999781, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1097304483, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586973780
]⟩

private def group17_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509555215, group17_pathWords54, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords54.checked 19138509555215 = true from checked_of_cells (cells := group17_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w4394, some w120, some w4199, none, none, some w13, none, none,
  some w30139, some w30235, some w15524, some w119, none, none, some w31927, some w12, none, none, none, some w25,
  none, none, some w3872, none, some w31926, none, none, none, none, none, some w77, none,
  some w31166, none, some w428, none, none, none, none, none, none, some w66, none, none,
  none, some w3332, none, none, none, none, none, none, some w31163, none, none, none,
  none, none, none, none, none, none, none, some w31712, none, none, none, none,
  none, none, none, none, none, none, some w32240, none, none, none, none, none,
  none, none, none, none, none, some w32677, none, none, none, none, none, none,
  none, none, none, none, none, none, some w25946, some w209, some w1282, some w7331, some w1260, some w18714,
  some w80, some w449, none, none, some w183, some w7310, some w26598, some w4779, some w1259, some w27721, some w85, some w204,
  none, none, none, some w7851, some w111, none, some w27414, some w7374, some w1167, none, none, none,
  none, none, some w26599, some w168, some w27417, some w1584, some w2603, some w5599, none, none, none, none,
  none, some w308, some w169, none, some w4806, some w5052, none, none, none, none, none, none,
  some w27413, some w28162, none, none, none, none, none, none, none, none, none, some w28161,
  some w28867, none, none, none, none, none, none, none, none, none, some w28866, some w29500,
  none, none, none, none, none, none, none, none, none, some w29498, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, none, some w3810, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24895
]
private def group17_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 361627223905, 444690940705, 517982078305, 0, 0,
  728121033505, 0, 0, 224858240530, 299196965170, 361606121890, 444690940690, 0, 0,
  654816003490, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 654815962435, 0, 0, 0, 0, 0, 371390554420, 0,
  517985407540, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120763205, 0, 0, 0, 0,
  0, 0, 517985284630, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183159655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662837532280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709795866505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14053640033, 18630613537, 23211909681, 27793183793, 32374080289, 36945741153,
  40926266145, 45507564593, 0, 0, 14049315234, 18699810322, 24319058226, 27793183794, 32374080274,
  36340712866, 40926266130, 45507564594, 0, 0, 0, 18699810323, 23211909651, 0,
  32374087971, 36945618243, 40926290451, 0, 0, 0, 0, 0, 24319058228,
  27793170740, 32374087988, 36345356596, 40926290484, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32374080278, 36948947478, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948947303, 41427345767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427342968, 44362241656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44362196873, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2557891634, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589332020
]⟩

private def group17_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863631648295, group17_pathWords55, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords55.checked 18863631648295 = true from checked_of_cells (cells := group17_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w30067, some w166, some w241, none, none, some w2691, none, some w31936, none, none, none,
  some w19350, some w240, some w4016, some w788, none, none, some w31935, some w50, none, none, none, some w25,
  some w3077, some w731, some w2614, none, none, some w56, none, none, none, none, some w5884, none,
  some w5894, none, some w31949, none, none, none, none, none, none, some w4841, none, none,
  none, some w374, none, none, none, none, none, none, some w8041, none, none, none,
  none, none, none, none, none, none, none, some w8706, none, none, none, none,
  none, none, none, none, none, none, some w8731, none, none, none, none, none,
  none, none, none, none, none, some w8750, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w18046, some w209, some w2492, none, some w3161, some w4162,
  some w28606, none, none, none, none, some w3823, some w2491, some w1343, some w3160, some w27739, some w124, some w88,
  none, none, none, some w158, some w111, some w1354, some w2169, some w3994, some w1167, some w93, none, none,
  none, none, some w563, some w5537, some w18512, some w10247, some w3066, some w546, none, none, none, none,
  none, some w675, some w5548, none, some w564, some w1274, none, none, none, none, none, none,
  some w12949, some w18750, none, none, none, none, none, none, none, none, none, some w13047,
  some w15349, none, none, none, none, none, none, none, none, none, some w13149, some w15415,
  none, none, none, none, none, none, none, none, none, some w13200, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, none, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14722
]
private def group17_pathWords56 : PathTable 10 := ⟨#[
  0, 152060929345, 217592587585, 299196965665, 0, 0, 517982086465, 0, 654818059585,
  0, 0, 0, 233951613970, 299196965650, 361102805410, 444690940210, 0, 0,
  654817969570, 728121033010, 0, 0, 0, 298089816595, 361090352995, 444690940195, 517981947235,
  0, 0, 728121032995, 0, 0, 0, 0, 389104939540, 0,
  517985415700, 0, 654820647700, 0, 0, 0, 0, 0, 0,
  444690739525, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517985276470, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183029095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662835443320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709762443145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 14621975873, 18630613537, 24319058721, 0, 32374088481, 36945749313,
  40926290481, 0, 0, 0, 0, 18699810354, 24319058706, 27793183762, 32374088466,
  36342678946, 40926265650, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374079779, 36945610083, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793171220, 32374088468, 36949078548, 40926290452, 45507555860, 0, 0, 0, 0,
  0, 27793170757, 32373879109, 0, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32374079798, 36948939318, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948939623, 41427215207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427220088, 44360152696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360230793, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589340180
]⟩

private def group17_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863631651343, group17_pathWords56, 3, [1, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group17_pathWords56.checked 18863631651343 = true from checked_of_cells (cells := group17_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w4423, none, none, none,
  some w26, some w2, some w136, some w788, some w15609, none, some w4422, some w50, none, none, none, none,
  some w30490, some w731, some w19599, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w833, none,
  some w31938, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w7907,
  some w353, none, none, none, some w1478, some w359, some w15, some w1343, some w15126, some w8532, some w363, some w88,
  none, none, none, none, some w18246, some w1354, some w18513, some w28168, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w997, some w3286, none, none, none, none, none,
  none, some w239, some w86, some w2339, some w18896, none, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group17_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 654819304225,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 444690940210, 517985419570, 0,
  654819304210, 728121033010, 0, 0, 0, 0, 389104943395, 444690940195, 517985419555,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 654819009445, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36344013601,
  40926290721, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27793183762, 32374088722,
  36344013586, 40926290706, 45507564562, 0, 0, 0, 0, 24319058963, 27793183763,
  32374088723, 36949082403, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36345360916, 40926290708, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 40926188453, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group17_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070608911, group17_pathWords57, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords57.checked 19001070608911 = true from checked_of_cells (cells := group17_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w697, some w13314, some w120, some w13355, none, some w31942, some w13, none, none,
  none, none, some w13313, some w119, some w13354, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, some w15669, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, some w1405, none,
  some w19763, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, some w2439, some w209, some w7312, some w7331, some w1260, some w13050,
  some w80, some w1275, none, none, some w183, none, some w26601, some w4779, some w1259, some w13049, some w85, some w1349,
  none, none, none, some w1463, some w111, none, none, some w15178, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w18898, none, none, none, none, none, none, none,
  some w1847, some w174, none, none, none, none, none, none, none, none, none, some w1979,
  some w167, none, none, none, none, none, none, none, none, none, some w2171, some w161,
  none, none, none, none, none, none, none, none, none, some w2396, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1786, none, none, none, some w24899, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11159
]
private def group17_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816625, 389104943905, 444690940705, 517985420065, 0, 654819303985,
  728121033505, 0, 0, 0, 0, 389104943890, 444690940690, 517985420050, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 654819303955, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 0, 654819136165, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 14067210785, 18630613537, 22657145377, 27793183793, 32374080289, 36949082913,
  40926266145, 45507560225, 0, 0, 14049315234, 0, 24319058994, 27793183794, 32374080274,
  36949082898, 40926266130, 45507560210, 0, 0, 0, 18916942355, 23211909651, 0,
  0, 36344013331, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 40926196389, 0, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877880, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506755465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744353, 0, 0,
  0, 2589344545, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2585867365
]⟩

private def group17_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18863631655463, group17_pathWords58, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords58.checked 18863631655463 = true from checked_of_cells (cells := group17_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w119, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, some w30637,
  none, some w31714, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w31713, some w3567, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, none, some w7331, none, some w526,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w168, none, some w1584, some w28873, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w174, some w3164, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28868, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23502,
  none, some w149, none, some w250, some w10041, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w9132, some w24900, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24890
]
private def group17_pathWords59 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 436635898420,
  0, 591185515060, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591183159670, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 0, 27793183793, 0, 36344969761,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793170740, 0, 36345356596, 41429701172, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36945605718, 40920822870, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427345784, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1126848113, 0, 1737073441, 0,
  2271560481, 2557893153, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2271584820, 2589356340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589208952
]⟩

private def group17_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509586983, group17_pathWords59, 2, [0, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords59.checked 19138509586983 = true from checked_of_cells (cells := group17_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w788, none, some w473, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w2560, some w227, some w56, none, none, none, none, some w27, some w10396,
  none, some w10437, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w15654, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w1354, none, some w881, some w1167, none, none, none,
  none, none, none, some w82, none, some w997, some w11533, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w761, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w28859, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23482, none, some w1385, none, some w14637,
  some w611, none, none, none, none, none, none, some w5211, none, some w17518, some w12616, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3261, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24886
]
private def group17_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 436635906580,
  0, 591185523220, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183029110, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27793183763,
  0, 36344959651, 40926290451, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 36345360916, 41429709332, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 40922911830, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427215224, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1093293683, 0,
  1737073171, 0, 2271584787, 2557891603, 0, 0, 0, 0, 0,
  0, 1737073172, 0, 2271584788, 2557714964, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589201272
]⟩

private def group17_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509685263, group17_pathWords60, 2, [2, 3, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords60.checked 19138509685263 = true from checked_of_cells (cells := group17_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, some w614, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, some w158, some w111, some w1321, some w424, some w2149, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, some w1218, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group17_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 18630613539, 23211909651, 27793183779,
  32374080019, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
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

private def group17_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509685271, group17_pathWords61, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group17_pathWords61.checked 19138509685271 = true from checked_of_cells (cells := group17_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w84, none, none, none, none, none, none,
  some w26, some w2, none, some w83, none, some w11726, some w228, some w50, none, none, none, some w25,
  none, some w322, none, some w13394, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, none, some w31916, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w202, some w2251, none, none,
  some w4805, none, none, none, none, some w51, some w203, some w1343, some w1920, some w13051, some w5029, some w88,
  none, none, none, some w158, some w1120, some w1354, some w2169, some w15241, some w11483, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, some w7373, some w1948, none, none, none, none, none, none, none,
  some w725, some w90, some w28568, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w24269,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6070
]
private def group17_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591185527090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591185527075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654782442070, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 22675039009, 27186993697, 0, 0,
  40924193569, 0, 0, 0, 0, 18630613554, 22675038994, 27793183762, 32374079794,
  36949095442, 40924193554, 45507564562, 0, 0, 0, 18630613539, 22675038739, 27793183763,
  32374079779, 36949095443, 40924193299, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36945610597, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40923900502, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2269487635, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586973304
]⟩

private def group17_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138509816335, group17_pathWords62, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group17_pathWords62.checked 19138509816335 = true from checked_of_cells (cells := group17_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group17_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, none, some w11260, some w15, some w1343, some w1920, some w913, some w363, some w88,
  none, none, none, some w14901, some w111, some w1354, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, some w1009, none, none, none, none,
  none, some w675, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w12633
]
private def group17_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 0, 17590278706, 23211909906, 27793183762, 32374079794,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 17590278691, 23211909651, 27793183763,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589358100
]⟩

private def group17_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138511651343, group17_pathWords63, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group17_pathWords63.checked 19138511651343 = true from checked_of_cells (cells := group17_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch32 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group17_seed0, group17_seed1, group17_seed2, group17_seed3, group17_seed4, group17_seed5, group17_seed6, group17_seed7, group17_seed8, group17_seed9, group17_seed10, group17_seed11, group17_seed12, group17_seed13, group17_seed14, group17_seed15, group17_seed16, group17_seed17, group17_seed18, group17_seed19, group17_seed20, group17_seed21, group17_seed22, group17_seed23, group17_seed24, group17_seed25, group17_seed26, group17_seed27, group17_seed28, group17_seed29, group17_seed30, group17_seed31, group17_seed32, group17_seed33, group17_seed34, group17_seed35, group17_seed36, group17_seed37, group17_seed38, group17_seed39, group17_seed40, group17_seed41, group17_seed42, group17_seed43, group17_seed44, group17_seed45, group17_seed46, group17_seed47, group17_seed48, group17_seed49, group17_seed50, group17_seed51, group17_seed52, group17_seed53, group17_seed54, group17_seed55, group17_seed56, group17_seed57, group17_seed58, group17_seed59, group17_seed60, group17_seed61, group17_seed62, group17_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group18_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, none, some w788, some w131, none, some w9487, some w50, none, none, none, some w25,
  none, some w731, some w921, none, some w8077, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w31852, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w5522, some w14, some w4776, some w3061, none,
  some w353, none, none, none, some w7305, some w5800, some w15, some w5809, some w10177, some w913, some w363, some w88,
  none, none, none, some w10121, some w111, some w10152, some w9256, some w881, some w1167, some w93, none, none,
  none, none, some w563, some w82, none, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, some w6153, some w1542, none, none, none, none, none, none,
  some w725, some w90, some w28490, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24103, none,
  some w24678, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group18_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508224447250, 0,
  662875685170, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 508224446995,
  0, 662875685155, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653928867175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 19451454241, 23211909921, 27787633441, 31764027937, 0,
  40926290721, 0, 0, 0, 15659926546, 19451454226, 23211909906, 27787633426, 31770379282,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 19451453971, 23211909651, 27787633171,
  31770379283, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 41373960037, 43789879141, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40870554198, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2017829395, 0, 2554700307, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group18_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138526331407, group18_pathWords0, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords0.checked 19138526331407 = true from checked_of_cells (cells := group18_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w8687, none, some w8736, some w13, none, none,
  none, some w2, none, some w119, some w8686, none, some w8735, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w11731, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w10108, some w11251, some w5522, some w14, some w8491, some w1260, some w526,
  some w80, some w7983, none, none, some w183, some w5800, some w15, some w8490, some w1259, none, some w85, some w7982,
  none, none, none, some w10121, some w111, some w10152, some w2020, none, some w1167, none, none, none,
  none, none, some w264, some w168, none, some w1584, some w2603, none, none, none, none, none,
  none, some w308, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w13093, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5218, some w17841, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group18_pathWords1 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 508326069025, 0, 662875685665,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 508326069010, 0,
  662875685650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653960324455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364959281, 14100617761, 19451454241, 23211909921, 27289731873, 32374080289, 36344969761,
  40926266145, 44400395041, 0, 0, 14049315234, 19451454226, 23211909906, 27289731858, 32374080274,
  0, 40926266130, 44400395026, 0, 0, 0, 19451453971, 23211909651, 27787633171,
  31764027939, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36345356596, 40926290484, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40872520278, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2554700577, 2775024689, 0, 0, 0, 0, 0, 0,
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

private def group18_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138526331431, group18_pathWords1, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords1.checked 19138526331431 = true from checked_of_cells (cells := group18_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w228, some w50, none, none, none, some w25,
  none, some w731, none, none, some w227, some w56, none, none, none, none, some w27, none,
  some w699, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w275, none,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w289, some w913, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w1158, some w881, some w1167, some w93, none, none,
  none, none, some w563, some w9234, some w3662, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, some w4811, some w2081, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4748, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w17655
]
private def group18_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 31768290081, 0,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 31768290066,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  31768289811, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27788980756, 31768289812, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 41373948022, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1166647827, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2556047892
]⟩

private def group18_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138543108623, group18_pathWords2, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords2.checked 19138543108623 = true from checked_of_cells (cells := group18_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w7458, none, some w228, some w50, none, none, none, some w25,
  none, some w731, some w8031, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w550, none, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w342, some w14, none, none, none,
  some w353, none, none, none, some w1570, some w349, some w15, some w1343, some w9258, some w913, some w363, some w88,
  none, none, none, some w1431, some w111, some w1354, some w9259, some w881, some w1167, some w93, none, none,
  none, none, some w1687, some w82, some w7351, some w997, some w7939, none, none, none, none, none,
  none, some w1816, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14594, none,
  some w12611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group18_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 509115449650, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 509115449635,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15729054738, 18631729938, 23211909906, 27793183762, 31819715602,
  36344959906, 40926290706, 45507564562, 0, 0, 0, 18631729683, 23211909651, 27793183763,
  31819715603, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32318829076, 36345360916, 40908763668, 0, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019926547, 0, 2556797459, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group18_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138576663055, group18_pathWords3, 3, [2, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords3.checked 19138576663055 = true from checked_of_cells (cells := group18_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, some w9439, none, some w110, some w13, none, none,
  none, some w2, none, some w119, some w9438, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, none, some w428, none, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w14, some w8501, some w1260, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w8500, some w1259, none, some w85, some w1358,
  none, none, none, some w1431, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w1968, some w168, some w9267, some w1584, some w10267, none, none, none, none, none,
  none, some w2332, some w169, none, none, none, none, none, none, none, none, none,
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
private def group18_pathWords4 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 509115450145, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 509115450130, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23211909921, 28079112993, 32374080289, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 28079112978, 32374080274,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 32318824756, 36345356596, 40908759348, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 0, 0, 0, 0, 0, 0,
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

private def group18_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138576663079, group18_pathWords4, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords4.checked 19138576663079 = true from checked_of_cells (cells := group18_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w1044, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w1327, some w227, some w56, none, none, none, none, some w27, some w7451,
  none, none, some w550, some w461, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  some w353, none, none, none, some w7844, some w683, some w15, some w1343, some w1920, some w11416, some w363, some w88,
  none, none, none, some w678, some w111, some w1354, some w2169, some w10216, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w15108, some w997, some w3066, some w1588, none, none, none, none,
  none, some w675, some w86, none, none, some w1203, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2800, none, none, none, none,
  none, some w10075, none, none, none, none, none, none, none, none, none, some w7821
]
private def group18_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 581519383090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  581519383075, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444681366100,
  0, 0, 654820651540, 700643309140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  40926290721, 0, 0, 0, 15659927826, 18630611250, 23211909906, 27793183762, 32374079794,
  36345385266, 40926290706, 45507564562, 0, 0, 0, 18630611235, 23211909651, 27793183763,
  32374079779, 36345385251, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32364505684, 36345360916, 40926290452, 43513312852, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 43790206821, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413203, 0,
  0, 0, 0, 0, 2775025939, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775025940
]⟩

private def group18_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19138777989647, group18_pathWords5, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords5.checked 19138777989647 = true from checked_of_cells (cells := group18_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w3075, some w166, some w3, none, some w30728, none, none, none, some w2469, none, none,
  some w26, some w2, none, some w10401, none, some w2999, some w228, some w579, none, none, none, some w25,
  none, some w731, none, some w2837, some w227, some w56, none, none, none, none, some w27, some w15564,
  none, some w10425, some w550, some w10470, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w15730,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18015, some w18059, some w116, some w14, some w26885, some w27347, some w3841,
  some w353, some w3687, none, none, some w613, some w121, some w15, some w1343, some w18484, some w3989, some w363, some w3857,
  none, none, none, some w158, some w111, some w1354, some w2169, some w881, some w1167, some w93, none, none,
  none, none, some w656, some w82, some w18446, some w997, some w3066, some w15420, none, none, none, none,
  none, some w773, some w86, none, none, some w1110, none, none, none, none, none, none,
  some w832, some w90, none, some w19149, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17518, none, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2529
]
private def group18_pathWords6 : PathTable 10 := ⟨#[
  0, 181353801025, 217592587585, 298089816865, 0, 444683429185, 0, 0, 0,
  696749876545, 0, 0, 251665994770, 298089816850, 0, 444683932690, 0, 581519358370,
  654820250530, 702637560850, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  581519354515, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444683332180,
  0, 581526172180, 654820651540, 710406648340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 709762455670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364960561, 15442795041, 18630611745, 23211909921, 27792745793, 32366568769, 36345385761,
  40926290721, 44400415521, 0, 0, 15442793490, 18630611730, 23211909906, 27793183762, 32367072274,
  36345385746, 40926290706, 44400415506, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32374079779, 36344959651, 40926290451, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 31770358292, 36345360916, 40926290452, 44400415508, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 44360243318, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271584788, 0, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2719241848
]⟩

private def group18_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19139583296015, group18_pathWords6, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords6.checked 19139583296015 = true from checked_of_cells (cells := group18_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4634, none, some w1592, some w614, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w15564,
  none, some w3566, some w122, some w3575, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3574,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, none, none, some w3841,
  some w353, some w3687, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w502, some w1325, some w5294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, some w2659, some w193, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3808, some w24734, some w1943,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group18_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444683932705, 0, 581519452465, 654820256305,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444683332180,
  0, 581526171940, 654820651300, 710406648100, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 0, 0, 36345385761,
  40926290721, 44400415521, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36345360676, 40926290724, 44400415524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  2271585057, 2557891617, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271585060, 2557893156, 2744677972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group18_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19139583296023, group18_pathWords7, 2, [0, 3, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords7.checked 19139583296023 = true from checked_of_cells (cells := group18_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w807, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w15564,
  none, none, some w428, some w419, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18015, some w18059, some w116, some w14, some w7331, some w1260, some w3841,
  some w80, some w3687, none, none, some w183, some w121, some w15, some w4779, some w1259, some w3989, some w85, some w3857,
  none, none, none, some w158, some w111, none, none, none, some w1167, none, none, none,
  none, none, some w264, some w168, some w27345, some w1584, some w2603, some w1036, none, none, none, none,
  none, some w308, some w169, none, none, some w1110, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2525,
  none, none, none, none, some w10041, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10042, some w17842,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group18_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 581519514145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444683332180,
  0, 0, 654820647220, 696113460820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11364960561, 15442795041, 18630611745, 23211909921, 27793183793, 32374080289, 36345385761,
  40926266145, 44400415521, 0, 0, 14049315234, 18630611730, 23211909906, 27793183794, 32374080274,
  36345385746, 40926266130, 44400415506, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40926290451, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32366471764, 36345356596, 40926290484, 43546867284, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 0, 43507091301, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413233, 0, 0, 0,
  0, 2557893153, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557893172, 2775025972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group18_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19139583296039, group18_pathWords8, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group18_pathWords8.checked 19139583296039 = true from checked_of_cells (cells := group18_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, none, some w228, some w50, none, none, none, some w25,
  none, some w731, none, none, some w227, some w56, none, none, none, none, some w27, some w3558,
  none, some w689, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, some w2748, none, some w350,
  some w353, none, none, none, none, some w51, some w15, some w2807, some w1920, some w360, some w363, some w88,
  none, none, none, some w158, some w111, some w7875, some w2169, some w1217, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w6920, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w86, none, none, none, none, none, none, none, none, none,
  some w725, some w90, none, some w5574, none, none, none, none, none, none, none, some w781,
  some w113, some w2172, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, some w1385, none, none,
  none, none, none, none, none, none, none, some w3646
]
private def group18_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444686021140,
  0, 581525189140, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 27792876321, 0, 36345324321,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27792876306, 32374079794,
  36345324306, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27792876051,
  32374079779, 36345324051, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369160724, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 43507882102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43789867399, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704604180
]⟩

private def group18_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19142804521487, group18_pathWords9, 3, [2, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords9.checked 19142804521487 = true from checked_of_cells (cells := group18_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, some w3191, some w9451, some w228, some w50, none, none, none, some w25,
  none, some w731, some w3190, some w11709, some w227, some w56, none, none, none, none, some w27, none,
  some w9440, none, some w550, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w3983, none,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w4154, some w10221, some w363, some w88,
  none, none, none, some w158, some w111, some w1354, some w7892, some w12995, some w1167, some w93, none, none,
  none, none, some w563, some w82, some w18491, some w997, some w3066, none, none, none, none, none,
  none, some w675, some w1402, some w5555, none, none, none, none, none, none, none, none,
  some w725, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, some w6164, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4534, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w17628
]
private def group18_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 517918167970, 581593022770,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 517918167715,
  581593022755, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517918568980, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32369910561, 0,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32369910546,
  36349563922, 40926290706, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27793183763,
  32369910291, 36349563923, 40926290451, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32369910292, 36345360916, 40926290452, 0, 0, 0, 0, 0,
  0, 27793170757, 31837069637, 36349550917, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 43507870087, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164550675, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2522493460
]⟩

private def group18_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19147099488783, group18_pathWords10, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords10.checked 19147099488783 = true from checked_of_cells (cells := group18_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w788, none, some w5899, some w228, some w50, none, none, none, some w25,
  none, some w731, none, some w6206, some w227, some w56, none, none, none, none, some w27, none,
  none, some w7468, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w369, some w14, none, none, some w3993,
  some w353, none, none, none, some w1740, some w377, some w15, some w1343, some w1920, some w3992, some w363, some w88,
  none, none, none, some w1269, some w111, some w1354, some w2169, some w15218, some w1167, some w93, none, none,
  none, none, some w1900, some w82, none, some w997, some w7936, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w14637,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9136
]
private def group18_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 0, 590395741090,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690940195, 0,
  590395740835, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 590396142100, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630681377, 23211909921, 0, 0, 36899758881,
  40926290721, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27793183762, 32374079794,
  36899758866, 40926290706, 45507564562, 0, 0, 0, 18630681107, 23211909651, 27793183763,
  32374079779, 36899758611, 40926290451, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36345360916, 40640328212, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271584787, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100630
]⟩

private def group18_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19155689423375, group18_pathWords11, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords11.checked 19155689423375 = true from checked_of_cells (cells := group18_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w120, none, some w1859, some w110, some w13, none, none,
  none, some w2, none, some w119, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  none, some w19673, some w428, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1093, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, some w1212, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1401, some w1704, some w369, some w14, some w15049, some w1260, some w914,
  some w80, some w982, none, none, some w183, some w377, some w15, some w15048, some w1259, some w988, some w85, some w1015,
  none, none, none, some w1269, some w111, none, none, some w15218, some w1167, none, none, none,
  none, none, some w1617, some w168, none, some w1584, some w18842, none, none, none, none, none,
  none, some w1870, some w169, some w1848, none, none, none, none, none, none, none, none,
  some w1977, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w1433, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w250, some w2327, some w4556, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1868, some w1595, none, none, none, none, none, none, none, none,
  none, some w5224
]
private def group18_pathWords12 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690940705, 0, 590395750945, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 444690940690, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 590396137780, 654820647220, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 582406452310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 696108017560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433038897, 14049319457, 18630681377, 23211909921, 27810677537, 32374080289, 36899734305,
  40926266145, 45489668897, 0, 0, 14049315234, 18630681362, 23211909906, 27810677522, 32374080274,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 18630681107, 23211909651, 0,
  0, 36899758611, 40926290451, 0, 0, 0, 0, 0, 23212990772,
  27793170740, 0, 36345356596, 40640323892, 0, 0, 0, 0, 0,
  0, 27810468677, 32373871429, 36400403269, 0, 0, 0, 0, 0,
  0, 0, 0, 32650638422, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560481, 2539995937, 2843104305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587121272,
  2721339000, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721339001
]⟩

private def group18_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19155689423399, group18_pathWords12, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords12.checked 19155689423399 = true from checked_of_cells (cells := group18_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w4027, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w310,
  some w195, some w63, some w3082, none, some w2462, some w0, none, none, none, none, some w7, none,
  some w72, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w3089, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3822, some w14, some w987, some w5262, some w290,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w363, none,
  none, none, none, some w4139, some w2667, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w5552, some w6492, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14508, some w23791, none, none, none,
  some w24867, none, none, none, none, none, some w12507, none, none, none, some w3381, none,
  none, none, none, none, none, none, none, none, some w24723
]
private def group18_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 517984313905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 299196965395, 371390562835, 444690940435, 517984313875,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654816918085, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18699810337, 23211909921, 27793183777, 32374019617, 36344996641,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926290706, 0, 0, 0, 0, 20024091155, 24319058451, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36341627461, 40926067269, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1251505699, 1519941155,
  0, 0, 0, 2588238355, 0, 0, 0, 0, 0,
  1519941156, 0, 0, 0, 2586912340, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557879205
]⟩

private def group18_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826416663, group18_pathWords13, 3, [2, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group18_pathWords13.checked 19550826416663 = true from checked_of_cells (cells := group18_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w788, none, some w549, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, some w10444, some w56, none, none, none, none, some w27, some w6193,
  none, some w6209, some w550, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, some w7477, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1343, none, some w292, some w363, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, some w774, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9363, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w4314, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, some w1165, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w14720
]
private def group18_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690940210, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 654820655395, 728121032995, 0, 0, 0, 0, 371390558740, 436635902740,
  0, 591185519380, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591183032950, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 27793183762, 0,
  36344996626, 40926290706, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 40921928790, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427219064, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2271585042, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 2586973270, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2589201016
]⟩

private def group18_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826480143, group18_pathWords14, 2, [1, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords14.checked 19550826480143 = true from checked_of_cells (cells := group18_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w1927, none, some w1752, some w152, some w11, none, none,
  none, some w2, none, some w1926, none, some w1751, some w151, none, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, some w2265,
  none, none, none, none, none, none, none, none, some w5, some w3314, some w31906, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2388, none, some w2446,
  some w3167, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w181, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4005, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, some w6417, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10051
]
private def group18_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 435043201825, 0, 591167648545, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 435043201810, 0, 591167648530,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591164159845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 654765607510, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27289744161, 0, 36949095201,
  41411834657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 40922850390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 2589356833, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2588021624
]⟩

private def group18_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826545687, group18_pathWords15, 2, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords15.checked 19550826545687 = true from checked_of_cells (cells := group18_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w84, none, some w2699, some w152, some w11, none, none,
  none, some w2, none, some w83, none, none, some w151, none, none, none, none, none,
  some w195, some w63, none, some w572, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, none, some w2095, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w987, some w1466, some w290,
  some w4805, some w41, none, none, some w17, some w51, some w203, some w692, none, some w292, some w5029, none,
  none, none, none, none, some w6104, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w96, some w23, some w11482, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1223,
  some w4546, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group18_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 434991899425, 0, 591185527345, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  591185527315, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654783363670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27793183777, 32374080049, 36344996641,
  40924193569, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36344996626, 40924193554, 0, 0, 0, 0, 0, 24319050259, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923970134, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2271560211, 2557891619, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group18_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550826676759, group18_pathWords16, 3, [2, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords16.checked 19550826676759 = true from checked_of_cells (cells := group18_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w2180, none, some w2228, some w11, none, none,
  none, some w2, none, none, some w2179, none, some w2227, none, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, some w7, none,
  some w384, none, some w210, none, none, none, none, none, none, some w4, none, none,
  some w2366, none, none, none, none, none, none, none, some w5, none, some w690, none,
  none, none, none, none, none, none, none, some w6, some w31846, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25815, none, some w26315, none, none, some w4342, none,
  some w4007, none, none, none, none, some w26314, none, none, some w4785, none, some w4819, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12916, none, some w11535, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, none, some w1814, none, some w193, none, none, none, none, some w1498, none, none,
  some w3260, none, some w24905, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807, none, some w3133, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113
]
private def group18_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 508226536225, 0, 662589375265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508226536210, 0,
  662589375250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508326064420, 0, 662875681060, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662836426870, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653659514215, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9837115441, 0, 19954893601, 0, 0, 31770379041, 0,
  41429730081, 0, 0, 0, 0, 19954893586, 0, 0, 31770379026,
  0, 41429730066, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31770379044, 0, 41429730084, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 1164411666, 0, 0,
  1985258258, 0, 2589358130, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308, 0, 2587391572, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399
]⟩

private def group18_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550834803223, group18_pathWords17, 2, [0, 1, 3, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords17.checked 19550834803223 = true from checked_of_cells (cells := group18_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w132, none, some w152, some w11, none, none,
  none, some w2, none, none, some w131, none, some w151, none, none, none, none, none,
  some w195, some w63, some w4025, none, some w4038, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w4420, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w9195, some w5232, some w5522, some w2805, some w4776, some w7347, some w290,
  some w353, some w41, none, none, some w17, some w5800, some w2884, some w5809, some w708, some w292, some w363, none,
  none, none, none, none, some w1024, some w5808, some w424, some w3840, some w16, some w5587, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, none, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w7937, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w5218, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group18_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 508224447265, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 508326068755,
  0, 662875685395, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653943612775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805650481, 15659926561, 19451454241, 23211582241, 27787633441, 31770379297, 36344996641,
  40926290721, 45507564577, 0, 0, 15729124674, 19451454226, 23211582226, 27787633426, 31764027954,
  36344996626, 40926290706, 0, 0, 0, 0, 0, 23211910179, 27289731603,
  32374080019, 36345365011, 40926265875, 44400394771, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40871475798, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2554700577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group18_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550843191831, group18_pathWords18, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords18.checked 19550843191831 = true from checked_of_cells (cells := group18_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w3429, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, some w63, some w2690, none, some w2462, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w987, some w3399, some w290,
  some w3849, some w41, none, none, some w17, some w349, some w15, none, some w3664, some w292, some w3848, none,
  none, none, none, none, some w4991, some w3275, some w424, some w3840, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3278, some w502, some w3543, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w7275, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group18_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 509115449905, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 509115449875,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793183777, 32318464801, 36344996641,
  40908399393, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32318464786,
  36344996626, 40908399378, 0, 0, 0, 0, 0, 23229776403, 28079112723,
  32374080019, 36345365011, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32318828836, 36345360676, 40908763428, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2556797729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group18_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19550893523479, group18_pathWords19, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords19.checked 19550893523479 = true from checked_of_cells (cells := group18_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w1774, some w1, some w3, some w415, some w231, none, some w2559, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, some w13282,
  some w195, some w63, none, some w1956, some w2462, some w0, none, none, none, none, some w7, some w2157,
  none, none, some w122, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4135, some w4562, some w12807, some w14, some w987, some w1466, some w290,
  some w353, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w363, none,
  none, none, none, some w134, some w1024, some w554, some w424, some w3840, some w16, some w3070, none, none,
  none, none, some w73, some w22, some w6123, some w502, some w1325, some w474, none, none, none, none,
  none, some w87, some w21, none, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6384, none, none, none, none,
  none, some w12686, none, none, none, none, none, none, none, none, none, some w7822
]
private def group18_pathWords20 : PathTable 10 := ⟨#[
  0, 178365221425, 251665994785, 298089816865, 371390562865, 444690940465, 0, 581519970865, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 319278322195, 371390562835, 444690940435, 0,
  581519970835, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 444682287700,
  0, 0, 654820651300, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147827761, 15659927841, 19954895137, 23211909921, 27793183777, 32374080049, 36344996641,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926290706, 0, 0, 0, 0, 18630611475, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 44400415251, 0, 0, 0, 0, 23211909924,
  27793174820, 32365427284, 36345360676, 40926290724, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413219, 0,
  0, 0, 0, 0, 2775025955, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2775025956
]⟩

private def group18_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19551363285527, group18_pathWords20, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords20.checked 19551363285527 = true from checked_of_cells (cells := group18_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w19329, some w30161, some w19370, some w415, some w231, none, some w2091, some w31950, some w2620, none, none,
  none, some w19369, none, none, none, some w2090, none, some w2619, none, none, none, none,
  some w195, some w63, none, none, some w2462, some w0, none, none, none, none, none, none,
  none, some w3566, none, some w3575, none, none, none, none, none, some w30727, none, none,
  none, some w3327, none, none, none, none, none, none, some w31076, none, none, some w3574,
  none, none, none, none, none, none, none, some w31515, none, none, none, none,
  none, none, none, none, none, none, some w31781, some w89, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w12826, some w987, some w3833, some w3841,
  some w28607, some w3687, none, none, some w26036, some w121, none, none, some w3661, some w3989, none, some w3857,
  none, none, none, none, some w1024, some w554, some w424, some w3840, some w16, some w92, none, none,
  none, none, some w156, none, some w5004, some w18625, none, some w5294, none, none, none, none,
  none, some w191, some w27344, none, none, some w8612, none, none, none, none, none, none,
  some w222, some w27916, none, some w6177, none, none, none, none, none, none, none, some w272,
  some w28299, some w187, none, none, none, none, none, none, none, none, some w347, some w8620,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24307, none, some w10076, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25292
]
private def group18_pathWords21 : PathTable 10 := ⟨#[
  0, 157393848625, 247084721185, 319278322465, 371390562865, 444690940465, 0, 581519971105, 654820655665,
  705825379105, 0, 0, 0, 319278322450, 0, 0, 0, 581519971090,
  0, 705825379090, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  0, 654820655635, 728121033235, 0, 0, 0, 0, 0, 0,
  0, 581526171940, 0, 710406648100, 0, 0, 0, 0, 0,
  444683330725, 0, 0, 0, 704932054885, 0, 0, 0, 0,
  0, 0, 517863524950, 0, 0, 709778184310, 0, 0, 0,
  0, 0, 0, 0, 589235004775, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 631667054200, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211910177, 27793183777, 31764157217, 36345385761,
  40926290977, 44400415521, 0, 0, 15442795074, 18630611730, 0, 0, 31764157202,
  36345385746, 0, 44400415506, 0, 0, 0, 0, 23211910179, 27793179155,
  32374080019, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  0, 31770358052, 36345385764, 0, 44400415524, 0, 0, 0, 0,
  0, 27792708165, 32366470309, 0, 0, 44060739429, 0, 0, 0,
  0, 0, 0, 32366470230, 36827187798, 0, 44058253430, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 39479190887, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45418305144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271585313, 0, 2775025969, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2772571032
]⟩

private def group18_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19277022249495, group18_pathWords21, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords21.checked 19277022249495 = true from checked_of_cells (cells := group18_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, some w2089, some w1457, some w152, some w11, none, none,
  none, some w2, none, none, some w2088, none, some w151, none, none, none, none, none,
  some w195, some w63, some w19584, some w219, some w2462, some w0, none, none, none, none, some w7, none,
  some w513, none, some w122, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w987, some w3983, some w290,
  some w353, some w41, none, none, some w17, some w51, some w15, none, some w4154, some w292, some w363, none,
  none, none, none, none, some w1024, some w554, some w297, some w3840, some w16, some w92, none, none,
  none, none, some w73, some w22, some w9270, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3807
]
private def group18_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 517918204705, 581593023025, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517918204690, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 517918573075,
  581593022995, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517918568740, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793183777, 32369910561, 36344996641,
  40926290721, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369910546,
  36344996626, 40926290706, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  32369885715, 36345365011, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369910564, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1985622308
]⟩

private def group18_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19559416349207, group18_pathWords22, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords22.checked 19559416349207 = true from checked_of_cells (cells := group18_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, some w231, none, some w2093, some w152, some w11, none, none,
  none, some w2, none, none, none, some w2092, some w151, none, none, none, none, none,
  some w195, some w63, none, some w31575, some w2462, some w0, none, none, none, none, some w7, none,
  none, some w2912, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w987, some w1466, some w290,
  some w3674, some w41, none, none, some w17, some w377, some w15, none, none, some w292, some w3673, none,
  none, none, none, none, some w6103, some w4337, some w424, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w502, some w5023, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group18_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 444690940465, 0, 590395777825, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 590395777810,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 444690940435, 0,
  590396146195, 654820655635, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 590396141860, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793183777, 32374080049, 36344996641,
  40639963937, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36344996626, 40639963922, 0, 0, 0, 0, 0, 23212999187, 27810677267,
  32374080019, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36345360676, 40640327972, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group18_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19568006283799, group18_pathWords23, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords23.checked 19568006283799 = true from checked_of_cells (cells := group18_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w529, some w390, none, some w6571, some w11, none, none,
  some w26, some w2, some w285, some w600, some w977, none, some w8062, some w50, none, none, none, some w476,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, some w109,
  some w7464, none, some w1801, some w580, none, none, none, none, none, some w2997, none, none,
  some w19769, none, none, none, none, none, none, none, some w3307, none, none, none,
  none, none, none, none, none, none, none, some w3309, none, none, none, none,
  none, none, none, none, none, none, some w3321, none, none, none, none, none,
  none, none, none, none, none, some w3326, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1249, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1445, some w2341, some w124, some w88,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w201, some w82, some w10195, some w15245, some w1315, some w920, none, none, none, none,
  none, some w146, some w5261, some w18637, some w2215, none, none, none, none, none, none, none,
  some w159, some w5836, none, none, none, none, none, none, none, none, none, some w200,
  some w6499, none, none, none, none, none, none, none, none, none, some w234, some w6956,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group18_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690801985, 517986402865, 0, 654825432385,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 517986402610, 0,
  654825428050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 0, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 0, 0, 654825428005, 0, 0, 0, 0, 0,
  0, 0, 517982995030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146526055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251394680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700417664905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175105, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374149652, 36950057748, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 36350137381, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946657878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390712167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776104056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group18_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582228639, group18_pathWords24, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords24.checked 20100582228639 = true from checked_of_cells (cells := group18_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w2683, none, some w3, none, some w989, some w713, none, some w11739, some w13, none, none,
  some w26, some w2, some w824, some w600, some w712, none, some w8062, some w12, none, none, none, some w476,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w109,
  some w7464, none, some w1801, some w580, none, none, none, none, none, some w2307, none, none,
  some w31952, none, none, none, none, none, none, none, some w2456, none, none, none,
  none, none, none, none, none, none, none, some w2458, none, none, none, none,
  none, none, none, none, none, none, some w2465, none, none, none, none, none,
  none, none, none, none, none, some w2470, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1644, some w1287,
  some w80, some w1037, none, none, none, some w51, some w15, some w1845, some w1445, some w1314, some w85, some w88,
  none, none, none, none, none, none, some w3280, some w1946, some w123, some w176, none, none,
  none, none, some w201, some w82, some w10195, some w15245, some w1315, some w920, none, none, none, none,
  none, some w146, some w7357, some w27810, some w2215, none, none, none, none, none, none, none,
  some w159, some w7928, none, none, none, none, none, none, none, none, none, some w200,
  some w8587, none, none, none, none, none, none, none, none, none, some w234, some w7977,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, some w3132, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group18_pathWords25 : PathTable 10 := ⟨#[
  0, 160650863425, 0, 298089816865, 0, 444690810145, 517986403105, 0, 654825440545,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690797650, 517986403090, 0,
  654825428050, 728121033490, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517986394900, 0, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 0, 0, 654825439525, 0, 0, 0, 0, 0,
  0, 0, 517983179350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591149475175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662298580600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701172639625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373949729, 36950065953,
  40926266145, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32374150162,
  36950065938, 40926266130, 45507564562, 0, 0, 0, 0, 0, 0,
  32374149651, 36950065443, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374149652, 36950057748, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 36350148901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946842198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41393661287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43823289976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 2557891092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group18_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582228655, group18_pathWords25, 3, [3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords25.checked 20100582228655 = true from checked_of_cells (cells := group18_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, some w713, none, some w11739, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w109,
  some w13356, none, some w1801, some w1113, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w448, some w749, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1763, some w2335, some w1314, some w85, some w204,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w15130, some w13053, some w639, some w2175, none, none, none, none,
  none, some w146, some w21, some w618, some w2215, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8433
]
private def group18_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 517986403105, 0, 654825440545,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517986394420, 0, 654825427540, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175585, 32374150177, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793175634, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149684, 36950057268, 40926589220, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36350136901, 40926589221, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911845
]⟩

private def group18_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582228663, group18_pathWords26, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords26.checked 20100582228663 = true from checked_of_cells (cells := group18_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w390, none, some w9475, some w11, none, none,
  none, some w2, none, some w661, none, none, some w7486, none, none, none, none, some w1026,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w9444, none, some w31951, some w667, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w749, some w1523,
  some w79, some w41, none, none, some w436, some w51, some w15, some w3274, some w12954, some w12996, some w28608, some w1132,
  none, none, none, some w522, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w73, some w22, some w12953, some w18760, some w639, some w1131, none, none, none, none,
  none, some w400, some w21, some w618, some w4808, none, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w24156, none,
  none, none, none, none, none, none, none, none, some w515
]
private def group18_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517986402865, 0, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  654825428290, 0, 0, 0, 0, 283826948515, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  517986390820, 0, 654825428260, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32374149426,
  36350137666, 40926589266, 45507563826, 0, 0, 0, 17807411619, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149412, 36950053668, 40926589220, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36350136901, 40926589461, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 2023384339, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044
]⟩

private def group18_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582228695, group18_pathWords27, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords27.checked 20100582228695 = true from checked_of_cells (cells := group18_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w977, none, none, some w50, none, none, none, some w1360,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, none, some w4035, some w5382, none, none, none, none, none, some w31, some w10419, none,
  some w834, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, none, some w8521, some w1067,
  none, none, none, none, some w436, some w51, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w1173, some w2073, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w11390, some w8554, some w1315, some w1451, none, none, none, none,
  none, some w400, some w15127, some w1422, some w4808, some w2304, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w12557, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group18_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 654825431380, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 517986201925, 0, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 0, 32373941841, 36946732353,
  0, 0, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374137620, 36946732308, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 32374137621, 36350140741, 40926589461, 45507552021, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 2023383571, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group18_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582230607, group18_pathWords28, 3, [2, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords28.checked 20100582230607 = true from checked_of_cells (cells := group18_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w31174, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w977, none, some w9476, some w50, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w7465, none, none, some w397, none, none, none, none, none, some w31, some w10419, none,
  some w834, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w2293, some w28175,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w2292, some w18638, some w124, some w142,
  none, none, none, some w1173, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w11390, some w13054, some w684, some w1451, none, none, none, none,
  none, some w239, some w9279, some w1422, some w1288, some w919, none, none, none, none, none, none,
  some w232, some w3843, none, none, none, none, none, none, none, none, none, some w268,
  some w4817, none, none, none, none, none, none, none, none, none, some w337, some w3685,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8430, some w3520, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group18_pathWords29 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517986202945, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517986402610, 0,
  654825444370, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517986398740, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517986201925, 0, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 32374149921, 36949865793,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32374149906,
  36350153746, 40926265650, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374137620, 36950061588, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32374137141, 36350140741, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937238, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878581, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group18_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582230799, group18_pathWords29, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords29.checked 20100582230799 = true from checked_of_cells (cells := group18_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, none, none, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w749, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1445, some w607, some w124, some w88,
  none, none, none, none, none, none, some w1446, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, some w8526, none, some w1315, some w546, none, none, none, none,
  none, some w239, some w86, some w8560, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w24154, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group18_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32374150177, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32374150162,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374141460, 0, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36949926213, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023383826, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group18_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232607, group18_pathWords30, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords30.checked 20100582232607 = true from checked_of_cells (cells := group18_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w31175, none, some w6571, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, none, some w8062, some w50, none, none, none, some w476,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, some w1801, some w580, none, none, none, none, none, some w31, some w8043, none,
  some w834, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w28177,
  some w6150, some w1037, none, none, none, some w51, some w15, none, some w1445, some w607, some w124, some w88,
  none, none, none, none, none, none, some w3280, some w1946, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8526, some w3996, some w1315, some w546, none, none, none, none,
  none, some w146, some w7896, some w8560, some w2215, some w897, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8431, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group18_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 517986264385, 0, 654825432385,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 0,
  654825428050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 654825427540, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517986263365, 0, 654825431365, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36949927233,
  40926127425, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32374149651, 36950065443, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32374141460, 36946989588, 40926589460, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32374141221, 36949926213, 40926589221, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882900, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group18_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582232719, group18_pathWords31, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords31.checked 20100582232719 = true from checked_of_cells (cells := group18_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w19603, none, some w2224, some w2624, none, none,
  none, some w2, some w136, none, some w19602, none, none, some w2623, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w4, some w19601, none,
  some w263, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2293, some w18759,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w2292, some w18758, some w4807, some w142,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w18515, some w18757, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24912, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4126
]
private def group18_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517986341665, 0, 654825444385,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 517986341650, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517986328885, 0, 654825427525, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32374149921, 36950004513,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32374149906,
  36950004498, 40926204690, 45507564306, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32374145589, 36949991733, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2590266145, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737072009
]⟩

private def group18_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582236951, group18_pathWords32, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords32.checked 20100582236951 = true from checked_of_cells (cells := group18_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, none, none, none, none, none,
  some w26, some w2, some w136, none, some w977, none, none, some w50, none, none, none, none,
  some w609, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w10419, none,
  some w834, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, some w8520, some w1067,
  none, none, none, none, some w1478, some w359, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w1173, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w201, some w82, some w11390, some w266, some w1315, some w1451, none, none, none, none,
  none, some w239, some w86, some w1422, some w1288, some w1359, none, none, none, none, none, none,
  some w1420, some w90, none, none, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  some w17478, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6397
]
private def group18_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517986402610, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517986201925, 0, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 32373941825, 36946732353,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32374137620, 36946650708, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023384082, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990402373
]⟩

private def group18_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582238735, group18_pathWords33, 3, [1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords33.checked 20100582238735 = true from checked_of_cells (cells := group18_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w30099, some w1, some w3, some w78, some w797, some w713, some w721, some w3880, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, some w19709,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w19706, none, none, none, none,
  none, none, none, none, none, none, some w19830, none, none, none, none, none,
  none, none, none, none, none, some w19907, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, none, some w1287,
  some w80, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, some w18763, some w639, none, none, none, none, none,
  none, none, none, some w618, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w19008, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w23665, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, none, some w3809, some w4123, none,
  none, none, none, none, none, none, none, some w631, some w11153, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group18_pathWords34 : PathTable 10 := ⟨#[
  0, 169813103665, 251665994785, 298089816865, 371390559265, 434926880545, 517986403105, 591149754145, 654752180785,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591203013445, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591201055015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123858040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714377078665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 0, 36950065953,
  40926266145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36950188340, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241464, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1413113633, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 2271883556, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557612869, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group18_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582294071, group18_pathWords34, 2, [0, 3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords34.checked 20100582294071 = true from checked_of_cells (cells := group18_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, some w19711, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, some w19517,
  some w1985, some w19710, some w3438, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18002, some w18039, some w1443, some w14, some w1688, some w2293, some w4356,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w6890, some w3653, some w18393, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w18392, some w21, some w18764, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w18876, some w1195, none, none, none, none, none, none, none, some w18762,
  some w35, none, none, none, none, none, none, none, none, none, some w19007, some w37,
  none, none, none, none, none, none, none, none, none, some w19163, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10052, some w17848,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25338
]
private def group18_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 591203026225, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 457824146260,
  517986398500, 591203013460, 654748919380, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613318961, 14338852641, 18583488289, 23211909921, 27173422881, 32374149921, 36350153761,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18633819939, 23263212051, 28614009939,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28614009141, 32373936709, 36950188341, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922010534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36950061351, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445167736, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44647393161, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590322980, 2792493908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790467465
]⟩

private def group18_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582294295, group18_pathWords35, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords35.checked 20100582294295 = true from checked_of_cells (cells := group18_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w2155,
  some w30299, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, some w3438, some w2570, none, none, none, none, none, some w4, some w11701, some w5082,
  some w263, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, some w749, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w12952, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w8389, none, some w23951, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, some w515, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group18_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 298141118995, 361440585235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 654748919380, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 517986136645, 591146676805, 654825427525, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 32374150177, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 32374133540, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1453950753, 0, 1917151793,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group18_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582295063, group18_pathWords36, 2, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords36.checked 20100582295063 = true from checked_of_cells (cells := group18_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30300, some w182, some w59, none, some w3880, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, some w790, none, none, none, none, none, some w4, some w1456, none,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w14, none, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, none, some w639, some w165, none, none, none, none,
  none, none, none, none, some w160, some w475, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2656,
  some w8389, none, none, none, some w1759, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, some w4975, some w17952, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25330
]
private def group18_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361440585265, 434906896945, 517983327265, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 0, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23211909921, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 0, 40926589220, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1115200049, 1453950753, 0, 0,
  0, 2557911841, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2844205925, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2788239241
]⟩

private def group18_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582298135, group18_pathWords37, 2, [0, 3, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords37.checked 20100582298135 = true from checked_of_cells (cells := group18_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w390, none, some w3880, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, some w2155,
  some w11643, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, some w211, some w1176,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4144, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w14938, some w3653, some w277, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14497,
  some w8389, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, none, none, some w4123, none,
  none, none, none, none, none, none, none, none, some w11164
]
private def group18_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 517986402865, 0, 654752180785,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 362565628435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26885003825, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18968244755, 23263212051, 27181681059,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1185515297, 1453950753, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 0, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586998341
]⟩

private def group18_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582302231, group18_pathWords38, 3, [0, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords38.checked 20100582302231 = true from checked_of_cells (cells := group18_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, some w390, some w1125, none, some w11, none, none,
  some w30116, some w2, none, none, none, some w745, some w31889, none, none, none, none, some w8002,
  none, some w859, some w205, none, some w31884, some w0, none, none, none, none, some w7, none,
  none, some w311, some w11735, none, none, none, none, none, none, some w4, none, some w31728,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w31723, none, none, none, none,
  none, none, none, none, none, none, some w32256, none, none, none, none, none,
  none, none, none, none, none, some w32700, none, none, none, none, none, none,
  none, none, none, none, none, some w25775, none, some w139, some w14, none, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w7308, some w15, none, none, some w27642, some w1694, none,
  none, none, none, some w6096, some w11304, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w26524, some w22, none, some w28188, some w639, none, none, none, none, none,
  none, some w27024, some w21, some w618, some w28901, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w28184,
  some w28893, none, none, none, none, none, none, none, none, none, some w28892, some w29543,
  none, none, none, none, none, none, none, none, none, some w29542, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11052, none, none, none, none,
  some w2872, none, none, none, none, none, none, none, none, none, some w24916
]
private def group18_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 517986402865, 591147587185, 0,
  728121033265, 0, 0, 212476781890, 298089816850, 0, 0, 0, 591146739010,
  654734681410, 0, 0, 0, 0, 298141118755, 0, 434900535715, 517986402835,
  0, 654733235875, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 654733190740, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591202955845, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591201051415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123800440, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376157065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754548337, 0, 18630613553, 23211909921, 0, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18633819922, 23211909906, 0, 0,
  36259390786, 41390925122, 0, 0, 0, 0, 18633819923, 23263211811, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263211812,
  27793174820, 0, 36950184740, 40926589220, 0, 0, 0, 0, 0,
  0, 28614005317, 32373936709, 36350136901, 41447141957, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36950065687, 41445237527, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237112, 44648509816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648503177, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1108838819, 0,
  0, 0, 0, 2590327315, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590446372
]⟩

private def group18_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582261271, group18_pathWords39, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group18_pathWords39.checked 20100582261271 = true from checked_of_cells (cells := group18_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w30459, none, some w390, some w107, some w4859, some w11, none, none,
  some w26, some w1775, some w30458, none, some w977, some w473, some w15666, some w50, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w13307, none,
  none, none, none, none, none, none, none, none, none, some w13333, none, some w13395,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w9205, some w2441, some w27030, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, some w27029, some w1445, some w15161, some w1091, some w88,
  none, none, none, none, none, none, some w1446, some w512, some w16, some w93, none, none,
  none, none, some w14979, some w12892, none, some w13055, some w1315, none, none, none, none, none,
  none, some w18395, some w86, some w1422, some w15354, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w15246,
  some w4377, none, none, none, none, none, none, none, none, none, some w15352, some w4179,
  none, none, none, none, none, none, none, none, none, some w15422, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23760, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780
]
private def group18_pathWords40 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 372211397185, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 251665994770, 298141119250, 372211396930, 0, 517986402610, 591152960530,
  654775309330, 728121033010, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211397140, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824215365, 0, 591203082565, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18633819953, 23263212321, 28614013505, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 28614013250, 32374150162,
  36300018706, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  32374150163, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23263212308,
  28614013460, 0, 36950192660, 40926589460, 0, 0, 0, 0, 0,
  0, 28614013253, 32373940549, 36350140741, 41447268677, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36950065463, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233528, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648445833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1453950770, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989
]⟩

private def group18_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582359583, group18_pathWords40, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords40.checked 20100582359583 = true from checked_of_cells (cells := group18_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w30460, none, some w713, some w107, some w4859, some w13, none, none,
  none, some w1775, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9205, some w2441, some w27031, some w749, some w1287,
  some w80, some w41, none, none, some w17, some w5238, some w2594, none, some w2335, some w1314, some w85, some w204,
  none, none, none, none, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17333, none, none, some w250, some w2283, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9153
]
private def group18_pathWords41 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 372211397665, 0, 517986403105, 591152960545, 654775309345,
  728121033505, 0, 0, 0, 298141119250, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819953, 23263212321, 28614013985, 32374150177, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1453950769, 0, 0,
  2271560481, 2590327585, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327672
]⟩

private def group18_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582359607, group18_pathWords41, 3, [0, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group18_pathWords41.checked 20100582359607 = true from checked_of_cells (cells := group18_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w1776, none, some w30797, none, some w31731, some w6571, none, none, none,
  some w26, some w1775, none, some w30796, some w977, some w473, some w15666, some w50, none, none, none, some w30177,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w13307, some w19518,
  some w7464, some w2459, some w31915, some w580, none, none, none, none, none, some w13333, none, some w13395,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w15656, none, none, none, none,
  none, none, none, none, none, none, some w15700, none, none, none, none, none,
  none, none, none, none, none, some w15732, none, none, none, none, none, none,
  none, none, none, none, none, some w17983, some w213, some w9205, some w2441, none, some w15129, some w1586,
  some w28567, some w1037, none, none, none, some w5238, some w2594, none, some w1445, some w15161, some w1091, some w88,
  none, none, none, none, none, none, some w3280, some w1946, some w123, some w176, none, none,
  none, none, some w14979, some w12892, some w10195, some w13055, some w1315, some w920, none, none, none, none,
  none, some w18394, some w86, some w18765, some w2215, some w739, none, none, none, none, none, none,
  some w159, some w90, some w761, some w1003, none, none, none, none, none, none, none, some w18761,
  some w15351, none, none, none, none, none, none, none, none, none, some w19006, some w15421,
  none, none, none, none, none, none, none, none, none, some w19162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17723, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25336
]
private def group18_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298141119265, 0, 457824216385, 0, 591203083585, 654825432385,
  0, 0, 0, 251665994770, 298141119250, 0, 457824212050, 517986402610, 591152960530,
  654775309330, 728121033010, 0, 0, 0, 279800617075, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 372211397140, 457824211540,
  517986394900, 591152960020, 654775308820, 728121025300, 0, 0, 0, 0, 0,
  457824215365, 0, 591203082565, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591201047095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123731320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714375051145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10043885361, 15729124641, 18633819953, 23263212321, 0, 32374149681, 36947060001,
  40923456801, 45507564081, 0, 0, 0, 18633819954, 23263212306, 0, 32374150162,
  36300018706, 41397146642, 45507564562, 0, 0, 0, 0, 0, 0,
  32374149651, 36950065443, 40926265635, 45507564051, 0, 0, 0, 0, 23263212308,
  28614013460, 32374149652, 36950192660, 40926589460, 45507564052, 0, 0, 0, 0,
  0, 28614013221, 32373940549, 36950192421, 40926589221, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36950057271, 41445233207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445102456, 44648440696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44646348681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590454292, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790406025
]⟩

private def group18_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582359695, group18_pathWords42, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group18_pathWords42.checked 20100582359695 = true from checked_of_cells (cells := group18_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, some w19518,
  none, some w31730, some w1801, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w17983, some w213, some w9205, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, some w26128, none, none, some w3280, some w512, some w16, some w176, none, none,
  none, none, some w7317, some w4579, some w352, some w4798, some w639, some w2993, none, none, none, none,
  none, some w18394, some w21, some w18765, some w2215, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w18761,
  some w4377, none, none, none, none, none, none, none, none, none, some w19006, some w4179,
  none, none, none, none, none, none, none, none, none, some w19162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3809, some w24918, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24914
]
private def group18_pathWords43 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 457824211540,
  0, 591203078740, 654825427540, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10043885361, 15729124641, 18633819953, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 17807612019, 0, 0,
  32374149651, 36950065683, 40926265875, 45507564051, 0, 0, 0, 0, 23263212324,
  28614013220, 32373936724, 36950192420, 40926589220, 45507351124, 0, 0, 0, 0,
  0, 28614013221, 32373936709, 36950192421, 40926589221, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36950057271, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445102456, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44646348681, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271883556, 2590454052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590319480
]⟩

private def group18_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582359703, group18_pathWords43, 3, [3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group18_pathWords43.checked 20100582359703 = true from checked_of_cells (cells := group18_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w1776, none, none, some w634, none, none, some w4441, none, none,
  some w26, some w1775, some w698, none, some w977, some w473, some w15666, some w50, none, none, none, none,
  some w30271, none, some w1038, none, none, some w56, none, none, none, none, some w13307, none,
  some w72, none, none, some w705, none, none, none, none, none, some w13333, some w10419, some w13395,
  some w834, some w800, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w15656, none, none, none, none,
  none, none, none, none, none, none, some w15700, none, none, none, none, none,
  none, none, none, none, none, some w15732, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w9205, some w2441, none, none, some w1067,
  some w6146, none, none, none, none, some w5238, some w2594, none, some w1445, some w15161, some w1091, some w88,
  none, none, none, some w26110, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w14979, some w12892, some w11390, some w13055, some w1315, some w1451, none, none, none, none,
  none, some w18395, some w86, some w1422, some w15354, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w15246,
  some w15351, none, none, none, none, none, none, none, none, none, some w15352, some w15421,
  none, none, none, none, none, none, none, none, none, some w15422, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w25349, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17843
]
private def group18_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298141119265, 0, 0, 517983069505, 0, 0,
  728117699905, 0, 0, 251665994770, 298141119250, 361107130210, 0, 517986402610, 591152960530,
  654775309330, 728121033010, 0, 0, 0, 0, 361086228595, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 372211397140, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  457824215365, 517986201925, 591203082565, 654825431365, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591201047095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123731320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714375051145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18633819953, 23263212321, 0, 0, 36946732353,
  40922932545, 0, 0, 0, 0, 18633819954, 23263212306, 0, 32374150162,
  36300018706, 41397146642, 45507564562, 0, 0, 0, 17488844915, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23263212308,
  28614013460, 32374137620, 36950192660, 40926589460, 45507552020, 0, 0, 0, 0,
  0, 28614013253, 32373940549, 36350140741, 41447268677, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36950065463, 41445233207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233528, 44648440696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648445833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2792563013, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2787194761
]⟩

private def group18_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582361615, group18_pathWords44, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords44.checked 20100582361615 = true from checked_of_cells (cells := group18_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w30295, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  some w72, none, none, some w705, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26131, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, none, some w26374, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, some w582, some w4798, some w639, some w4184, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24911
]
private def group18_pathWords45 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 361425897265, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17828513585, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 0, 22589118579, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 32373941844, 36950192420, 40926589220, 45507356244, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590118776
]⟩

private def group18_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582361623, group18_pathWords45, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords45.checked 20100582361623 = true from checked_of_cells (cells := group18_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w15526, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, some w15525, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, some w211, some w3088,
  some w263, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, some w25792, some w599, some w14939, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w18134, some w2594, none, none, some w246, some w6939, none,
  none, none, none, none, none, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w28179,
  some w4377, none, none, none, none, none, none, none, none, none, some w28884, some w4179,
  none, none, none, none, none, none, none, none, none, some w29534, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w17333, none, none, none, some w1759, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2068, some w14791, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25333
]
private def group18_pathWords46 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 362565628705, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 362565628690, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 517982987365, 591203078725, 654825427525, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9775449905, 15729124385, 18968245025, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18968245010, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 0, 0, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36949991735, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41444053880, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44629571465, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1453950769, 0, 0,
  0, 2557911841, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557678149, 2792559173, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2789357449
]⟩

private def group18_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582367767, group18_pathWords46, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords46.checked 20100582367767 = true from checked_of_cells (cells := group18_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, none, some w182, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, some w2155,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w2441, none, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, some w6890, some w3653, some w277, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group18_pathWords47 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 0, 434906896945, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298141118995, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 23263212321, 0, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 18633819939, 23263212051, 27181681059,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group18_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582425111, group18_pathWords47, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords47.checked 20100582425111 = true from checked_of_cells (cells := group18_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, none, some w3317, some w11, none, none,
  some w26, some w2, some w19433, some w83, some w977, none, some w3316, some w50, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w9244, some w749, some w4353,
  some w79, some w41, none, none, some w17, some w51, some w203, some w18396, some w1445, some w5012, some w124, some w88,
  none, none, none, none, some w26529, some w5814, some w1446, some w512, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1315, none, none, none, none, none,
  none, some w239, some w86, some w1422, some w3546, none, none, none, none, none, none, none,
  some w232, some w90, some w10273, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9978, none,
  none, none, some w2870, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17701
]
private def group18_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 0, 654786863905,
  728121033265, 0, 0, 251665994770, 298089816850, 372211401010, 434991899410, 517986402610, 0,
  654786863890, 728121033010, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 28614017585, 32374150177, 36311573281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 28614017330, 32374150162,
  36311573266, 40926265650, 45507564562, 0, 0, 0, 0, 23263212563, 28614017555,
  32374150163, 36950065683, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926589460, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36350140741, 40926589253, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40923960230, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2557911826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586920805
]⟩

private def group18_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582490655, group18_pathWords48, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords48.checked 20100582490655 = true from checked_of_cells (cells := group18_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19435, some w84, some w713, none, some w3317, some w13, none, none,
  none, some w2, some w19434, some w83, some w712, none, some w3316, some w12, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w18398, some w749, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w203, some w18397, some w2335, some w1314, some w85, some w204,
  none, none, none, none, some w9223, some w5814, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w10273, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9978, none,
  none, none, some w3812, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w10044
]
private def group18_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401505, 434991899425, 517986403105, 0, 654786863905,
  728121033505, 0, 0, 0, 298089816850, 372211401490, 434991899410, 517986403090, 0,
  654786863890, 728121033490, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 28614017825, 32374150177, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 28614017810, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 0, 23263212579, 28614017555,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960230, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2590327570, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557911877
]⟩

private def group18_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582490679, group18_pathWords49, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords49.checked 20100582490679 = true from checked_of_cells (cells := group18_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, some w31734, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, some w30247,
  some w3423, some w30799, some w205, some w31733, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, some w1801, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, some w4201, some w31917, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w27034, none, some w4353,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w23, some w8581, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5281, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w7798, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group18_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 591203160625, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 307252056595, 372211401235, 457824293395, 517986402835,
  591203160595, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 654825427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 654786565030, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 28614018337, 0, 36311573281,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41390593142, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2309379105, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group18_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582490775, group18_pathWords50, 2, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords50.checked 20100582490775 = true from checked_of_cells (cells := group18_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w30077, some w1, some w30249, some w4838, some w30801, some w390, some w31736, some w3317, some w11, none, none,
  none, some w30248, none, some w30800, none, some w31735, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, none, some w67, none, none, none, none, none, some w30798, none, some w31732,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w31721, none, none, none, none,
  none, none, none, none, none, none, some w32252, none, none, none, none, none,
  none, none, none, none, none, some w32696, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26258, some w202, some w9244, some w2293, some w4353,
  some w28906, some w1335, none, none, some w17, some w26259, some w203, some w27035, some w2292, some w5012, some w28905, some w1348,
  none, none, none, none, some w9223, some w5814, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w27033, some w21, some w28190, some w28904, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w2551, none, none, none, none, none, none, none, some w28182,
  some w28885, none, none, none, none, none, none, none, none, none, some w28887, some w29536,
  none, none, none, none, none, none, none, none, none, some w29538, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w12617, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group18_pathWords51 : PathTable 10 := ⟨#[
  0, 156642207025, 251665994785, 307252056865, 372211401265, 457824293665, 517986402865, 591203160865, 654786863905,
  728121033265, 0, 0, 0, 307252056850, 0, 457824293650, 0, 591203160850,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  457824280885, 0, 591203148085, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591200981575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663122683000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714358278025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19203253553, 22675039009, 28614017585, 32374149921, 36311573281,
  41447346977, 45507433249, 0, 0, 15729124674, 19203253554, 22675038994, 28614018354, 32374149906,
  36311573266, 41447346962, 45507433234, 0, 0, 0, 0, 23263212579, 28614017555,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 28614017589, 32373936709, 36950196789, 41447334197, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507421014, 0, 0,
  0, 0, 0, 0, 0, 36950061639, 41445167687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445172344, 44647392376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44647466889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557747509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group18_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582490903, group18_pathWords51, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords51.checked 20100582490903 = true from checked_of_cells (cells := group18_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30342, some w84, some w59, none, some w3317, some w208, none, none,
  none, some w2, some w30341, some w83, none, none, some w3316, some w207, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w1456, some w127,
  some w263, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25798, none, none, some w202, none, none, none,
  some w1646, some w41, none, none, none, none, some w203, none, none, none, some w1621, some w3692,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w160, some w475, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29532, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w11064, none, none, none, some w1759, some w244, none, none, none, none, some w9978, none,
  none, none, some w2870, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4975, some w4758, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1842
]
private def group18_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362800636705, 434991899425, 517983327265, 0, 654786863905,
  728118944545, 0, 0, 0, 298089816850, 362800636690, 434991899410, 0, 0,
  654786863890, 728118944530, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517986259525, 591146403685, 654825427525, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9790137905, 0, 0, 22675039009, 0, 0, 0,
  40924177185, 45507564577, 0, 0, 0, 0, 22675038994, 0, 0,
  0, 40924177170, 45507434034, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44611815305, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417061153, 0, 0,
  0, 2557911841, 2844222241, 0, 0, 0, 0, 1417061138, 0,
  0, 0, 2557911826, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2590184005, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735884169
]⟩

private def group18_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582494743, group18_pathWords52, 2, [0, 1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords52.checked 20100582494743 = true from checked_of_cells (cells := group18_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w390, none, some w3317, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w749, some w4353,
  some w28583, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w5012, some w28582, none,
  none, none, none, none, some w9223, some w5814, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w321, some w23, some w10273, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w11064, none, none, none, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group18_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 517986402865, 0, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 32374150177, 36311573281,
  40924259105, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36311573266, 40924259090, 0, 0, 0, 0, 0, 23263212579, 28614017555,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40923960230, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417061153, 0, 0,
  0, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group18_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582498839, group18_pathWords53, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords53.checked 20100582498839 = true from checked_of_cells (cells := group18_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, some w31726, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, some w2155,
  some w3423, none, some w205, some w31725, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3968, some w202, none, none, some w4353,
  some w79, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, some w407, some w639, none, none, none, none, none,
  none, none, none, some w618, some w1240, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w140, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  some w11064, none, none, some w7798, some w1759, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6841, none, none, some w3809, some w4123, none,
  none, none, none, none, none, none, none, some w631, some w17698, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6863
]
private def group18_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 591201071665, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 298141118995, 372211401235, 0, 517986402835,
  591201071635, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819937, 22675039009, 0, 0, 36311573281,
  40926265905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36946736724, 40926589220, 0, 0, 0, 0, 0,
  0, 0, 0, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 1417061153, 0, 0,
  2309379105, 2557911841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1453950756, 0, 0, 2271883556, 2557911844, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2586912581, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590327416
]⟩

private def group18_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582556183, group18_pathWords54, 2, [0, 3, 4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords54.checked 20100582556183 = true from checked_of_cells (cells := group18_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w4838, some w84, some w390, some w19708, some w3317, some w11, none, none,
  none, some w1775, none, some w83, none, some w19707, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  none, none, none, none, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9205, some w2441, some w9244, some w749, some w4353,
  some w19010, some w41, none, none, some w17, some w5238, some w2594, some w692, none, some w5012, some w19009, none,
  none, none, none, none, some w9223, some w5814, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, none, some w4798, some w639, none, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w6161, some w4179,
  none, none, none, none, none, none, none, none, none, some w6963, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group18_pathWords55 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 372211401265, 434991899425, 517986402865, 591201071905, 654786863905,
  728121033265, 0, 0, 0, 298141119250, 0, 434991899410, 0, 591201071890,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633819953, 23263212321, 28614017585, 32374150177, 36311573281,
  41445258017, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 27186993714, 0,
  36311573266, 41445258002, 0, 0, 0, 0, 0, 23263212579, 28614017555,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 0, 36950192420, 40926589220, 0, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445237624, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648511369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group18_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582621719, group18_pathWords55, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords55.checked 20100582621719 = true from checked_of_cells (cells := group18_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w10438, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w8681, some w205, some w9467, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w9473, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w749, some w11455,
  some w13106, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w13105, none,
  none, none, none, none, none, some w12893, some w1271, some w512, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w15168, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w12566, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group18_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 591203222065, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  591203222035, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374150177, 36950201377,
  40925307681, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40925307666, 0, 0, 0, 0, 0, 0, 28614022179,
  32374150179, 36950065683, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36329632036, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2270602017, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group18_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582752791, group18_pathWords56, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords56.checked 20100582752791 = true from checked_of_cells (cells := group18_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w713, none, some w485, some w13, none, none,
  none, some w2, none, none, some w712, none, none, some w12, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w15589, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15701, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14870, some w14878, some w7849, some w14, some w448, some w749, some w1287,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w2335, some w1314, some w85, some w204,
  none, none, none, some w3144, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w15088, none, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w15425, none, none, none, none, none, none,
  some w96, some w23, none, some w1356, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w15353, some w37,
  none, none, none, none, none, none, none, none, none, some w19167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17847
]
private def group18_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517986403105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 517986403090, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509650015045, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 663123858055, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899313713, 14049515553, 18633818673, 23211909921, 27793175585, 32374150177, 36950065953,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32374150194,
  36950065938, 40926266130, 45507564594, 0, 0, 0, 18633818643, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31853125940, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 44686250821, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41445241128, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648567433, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2790535817
]⟩

private def group18_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586422839, group18_pathWords57, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group18_pathWords57.checked 20100586422839 = true from checked_of_cells (cells := group18_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w390, none, some w9475, some w11, none, none,
  none, some w2, none, some w661, none, none, some w7486, none, none, none, none, some w1026,
  none, none, some w205, none, some w32266, some w0, none, none, none, none, some w7, some w344,
  some w9444, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, some w31841, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26061, some w7849, none, none, none, none,
  some w79, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3144, none, none, none, none, some w16, some w29562, none, none,
  none, none, none, none, none, none, some w639, some w1131, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23464, some w7251,
  none, none, none, none, some w1759, some w25353, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  some w2872, some w25680, none, none, none, none, none, none, none, none, some w2431, some w25352,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25334
]
private def group18_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 517986402865, 0, 654825432145,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  654825428290, 0, 0, 0, 0, 283826948515, 0, 0, 517986402835,
  0, 663161554195, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517986390820, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653444332135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15677793361, 18633818673, 0, 0, 0, 0,
  40926265905, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 0, 0,
  0, 0, 40926265875, 44686263571, 0, 0, 0, 0, 0,
  0, 0, 0, 40926589220, 45507563812, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983049297, 1164613665, 0, 0, 0,
  0, 2557911841, 2792891473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 2590327315, 2843886867, 0, 0, 0, 0,
  0, 0, 0, 0, 2557890852, 2792890708, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790339209
]⟩

private def group18_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586422871, group18_pathWords58, 2, [0, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords58.checked 20100586422871 = true from checked_of_cells (cells := group18_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w390, none, some w2224, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w1985, none, some w32265, some w67, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26162, some w14, some w27011, some w2293, some w4356,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, some w2292, none, some w5844, some w142,
  none, none, none, some w3144, none, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w73, some w22, some w5009, some w3407, some w162, some w365, none, none, none, none,
  none, some w87, some w27273, some w618, some w28908, none, none, none, none, none, none, none,
  some w96, some w23, some w2216, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, none, none, some w772, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10052
]
private def group18_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517986402865, 0, 654825444385,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517986398500, 0, 663161541460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583287841, 23211909921, 28613690673, 32374149921, 36350153761,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32374149906,
  0, 40926590274, 45507564306, 0, 0, 0, 18633818643, 0, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32374149924, 36950061348, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31853125941, 36350136901, 41447596341, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 0,
  0, 2557891361, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590322980
]⟩

private def group18_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586423063, group18_pathWords59, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group18_pathWords59.checked 20100586423063 = true from checked_of_cells (cells := group18_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w390, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w11701, none,
  some w263, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w7849, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w3144, some w26379, none, some w1271, some w512, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w12952, some w1109, some w639, some w1506, none, none, none, none,
  none, some w87, some w21, some w618, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23755, none, some w17440, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group18_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517986136645, 0, 654825427525, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 18633818673, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18633818643, 22591153683, 0,
  32374150179, 36950065683, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 32374133540, 36946712148, 40926589220, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1453949459,
  0, 1990820371, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group18_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586423831, group18_pathWords60, 3, [2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group18_pathWords60.checked 20100586423831 = true from checked_of_cells (cells := group18_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w390, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, some w211, none,
  some w263, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w749, some w1523,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, some w3144, some w14960, none, some w4155, some w512, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6466, none, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23673, none, some w14608, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2066
]
private def group18_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517986402865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32374150177, 36950065713,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18633818643, 22660350483, 0,
  32374145555, 36950065683, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416271905, 0, 2023384097,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1990398533
]⟩

private def group18_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586430999, group18_pathWords61, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group18_pathWords61.checked 20100586430999 = true from checked_of_cells (cells := group18_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w2904, some w1, some w1776, some w30304, none, some w390, some w107, some w4859, some w11, none, none,
  none, some w1775, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, none, some w0, none, none, none, none, some w2995, none,
  some w30827, none, some w62, some w1191, none, none, none, none, none, some w2998, none, some w3088,
  some w263, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w2916, none, none, none, none,
  none, none, none, none, none, none, some w2923, none, none, none, none, none,
  none, none, none, none, none, some w2927, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26182, some w2441, some w483, some w749, some w6926,
  some w418, some w41, none, none, some w17, some w5238, some w2594, none, none, some w246, some w6939, none,
  none, none, none, some w3144, some w26380, none, some w1271, some w512, some w16, some w92, none, none,
  none, none, some w7317, some w4579, some w6466, some w4798, some w639, some w2399, none, none, none, none,
  none, some w6911, some w21, some w618, some w5039, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5560,
  some w4377, none, none, none, none, none, none, none, none, none, some w1376, some w4179,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w2068, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24919
]
private def group18_pathWords62 : PathTable 10 := ⟨#[
  0, 156072773425, 251665994785, 298141119265, 361458460465, 0, 517986402865, 591152960545, 654775309345,
  728121033265, 0, 0, 0, 298141119250, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 0, 728121033235, 0, 0, 0, 0, 372211396900, 0,
  494232249940, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  457824211525, 0, 591203078725, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123792760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714376034185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18633422881, 23263212321, 27181750833, 32374150177, 36300018721,
  41397146657, 45507564577, 0, 0, 15729124674, 18633819954, 23263212306, 0, 0,
  36947060034, 40923456834, 0, 0, 0, 0, 18633818643, 22591153779, 0,
  32374150179, 36950065683, 40926265875, 45507564579, 0, 0, 0, 0, 23263212324,
  28614013220, 32247096916, 36950192420, 40926589220, 45502133844, 0, 0, 0, 0,
  0, 28614013509, 32373936709, 36350136901, 41447264837, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36950065719, 41445237047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 44648502136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2557678149, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2590454056
]⟩

private def group18_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586553879, group18_pathWords62, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group18_pathWords62.checked 20100586553879 = true from checked_of_cells (cells := group18_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group18_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w4838, some w84, some w390, none, some w3317, some w11, none, none,
  none, some w2, none, some w83, none, none, some w3316, none, none, none, none, none,
  some w3423, none, some w205, none, some w19831, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, some w127,
  some w263, none, none, none, none, none, none, none, some w5, none, some w260, none,
  none, none, none, none, none, none, none, some w6, some w19746, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w18003, some w18062, some w7849, some w202, some w9244, some w749, some w4353,
  some w19011, some w41, none, none, some w17, some w51, some w203, some w692, none, some w5012, some w7941, none,
  none, none, none, some w3144, some w9223, some w5814, some w1271, some w512, some w16, some w19168, none, none,
  none, none, some w73, some w22, some w6466, none, some w639, some w326, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w3288, some w3411, none, none, none, none, none, none, none, some w27524,
  some w28465, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w12634, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group18_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 372211401265, 434991899425, 517986402865, 0, 654786863905,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  654786863890, 0, 0, 0, 0, 0, 372211401235, 0, 517986402835,
  0, 663124148755, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392504135, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10859407921, 15675455521, 18633818673, 22675039009, 28614017585, 32374150177, 36311573281,
  41445259297, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36311573266, 40924178994, 0, 0, 0, 0, 18633818643, 23263212579, 28614017555,
  32374150179, 36950065683, 40926265875, 44648858131, 0, 0, 0, 0, 23211909924,
  27793174820, 32247096916, 0, 40926589220, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 34917213511, 40839570759, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2590474821, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group18_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586684951, group18_pathWords63, 3, [4, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group18_pathWords63.checked 20100586684951 = true from checked_of_cells (cells := group18_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch33 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group18_seed0, group18_seed1, group18_seed2, group18_seed3, group18_seed4, group18_seed5, group18_seed6, group18_seed7, group18_seed8, group18_seed9, group18_seed10, group18_seed11, group18_seed12, group18_seed13, group18_seed14, group18_seed15, group18_seed16, group18_seed17, group18_seed18, group18_seed19, group18_seed20, group18_seed21, group18_seed22, group18_seed23, group18_seed24, group18_seed25, group18_seed26, group18_seed27, group18_seed28, group18_seed29, group18_seed30, group18_seed31, group18_seed32, group18_seed33, group18_seed34, group18_seed35, group18_seed36, group18_seed37, group18_seed38, group18_seed39, group18_seed40, group18_seed41, group18_seed42, group18_seed43, group18_seed44, group18_seed45, group18_seed46, group18_seed47, group18_seed48, group18_seed49, group18_seed50, group18_seed51, group18_seed52, group18_seed53, group18_seed54, group18_seed55, group18_seed56, group18_seed57, group18_seed58, group18_seed59, group18_seed60, group18_seed61, group18_seed62, group18_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
