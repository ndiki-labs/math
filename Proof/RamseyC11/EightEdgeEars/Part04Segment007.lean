module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment006


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group13_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w132, none, some w38, some w847, none, none,
  some w26, some w2, some w285, none, some w131, none, some w354, some w2405, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w3576, none, none, none, none, none, none, some w34, none, some w813, some w5919,
  none, none, none, none, none, none, none, some w39, some w5908, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, none, none, some w1108, none,
  some w1298, some w283, none, none, none, none, none, none, some w1157, none, some w2815, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w657, some w795, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  none, none, some w2737, none, some w193, some w6424, none, none, none, none, none, none,
  some w6396, none, some w398, some w12705, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w8422, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group13_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 251665994770, 298089816850, 371390558530, 0, 508224447250, 0,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 726689679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 726689667190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265169255, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 0, 0, 31764026145, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 31764026130,
  0, 39601984530, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  1985250066, 0, 2557891602, 2839041042, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2468431207, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group13_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902691435039, group13_pathWords0, 2, [0, 1, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords0.checked 17902691435039 = true from checked_of_cells (cells := group13_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w1301, some w387, some w132, none, some w38, some w847, none, none,
  none, some w382, some w1300, some w386, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w568, none, none, none, none, none, none, some w5, none, some w559, some w6227,
  none, none, none, none, none, none, none, some w6, some w2617, some w53, none, none,
  none, none, none, none, none, none, some w495, some w3096, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6903, some w1108, none,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, none, some w4608, some w192, none, none, none, none, none, none, none, none,
  some w170, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7258, some w2737, none, some w193, some w6424, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w14837, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group13_pathWords1 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371322364705, 443548279585, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 0, 306646197010, 371322364690, 443548279570, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 726673946710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 726673946200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27721765665, 31764026145, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 0, 41390590038, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1732608801, 1985250081,
  0, 2557891617, 2839041057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2843939399,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group13_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902691697175, group13_pathWords1, 2, [0, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group13_pathWords1.checked 17902691697175 = true from checked_of_cells (cells := group13_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w1656, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w448, some w5817, some w188,
  some w80, some w1334, none, none, some w17, some w121, some w15, some w373, some w3062, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1106, none, some w1499, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 509115323425, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175585, 31819707425, 36946990113,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450742561, 0, 2019902241,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group13_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902699828023, group13_pathWords2, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords2.checked 17902699828023 = true from checked_of_cells (cells := group13_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, some w801, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w522, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w2214, some w165, none, none, none, none,
  none, some w146, some w1945, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7263, none, none, some w9188,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group13_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1988702500, 0, 0, 2844143908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group13_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704022167, group13_pathWords3, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group13_pathWords3.checked 17902704022167 = true from checked_of_cells (cells := group13_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w8511, none,
  some w1905, some w141, none, none, some w17, some w121, some w15, some w373, some w3062, none, none, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w162, some w2174, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w10348, none, none, none, none, none, none, none, some w272,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w5496, some w7297, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group13_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31819256865, 0,
  41395058721, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 31819707714,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45421439094, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2552313191, 2843882855,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group13_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704018199, group13_pathWords4, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords4.checked 17902704018199 = true from checked_of_cells (cells := group13_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w14, none, some w1313, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, some w484, none, none, some w165, none, none, none, none,
  none, none, some w1974, none, none, some w2084, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w1106, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14522, none, some w7263, none, none, some w9188,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group13_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 23211909921, 0, 32366810145, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 0, 31819240005, 0, 0, 45506302533, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1450742561, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451831588, 0, 1988702500, 0, 0, 2844143908, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group13_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704024087, group13_pathWords5, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords5.checked 17902704024087 = true from checked_of_cells (cells := group13_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  some w1101, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1319, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w1412, none, some w254, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w165, none, none, none, none,
  none, some w191, some w1974, some w871, some w160, some w2084, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9102, none, some w850, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2873
]
private def group13_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249698885, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22657143585, 27181750833, 32366810145, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22657143570, 0, 32373957954,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 36946650213, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416139553, 0, 1988731681,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874151
]⟩

private def group13_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902704030231, group13_pathWords6, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group13_pathWords6.checked 17902704030231 = true from checked_of_cells (cells := group13_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, none, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w188,
  some w80, some w1334, none, none, some w17, some w121, some w15, some w258, some w1157, none, some w85, some w1358,
  none, none, none, none, none, none, none, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w165, none, none, none, none,
  none, some w191, some w1974, none, some w160, some w2084, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, some w1499, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3377, none, none, some w7834, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9186
]
private def group13_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36946990113,
  40926266145, 45506446113, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 40926266130, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 40926122565, 45506302533, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 2019902241,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2019758661, 0, 0, 2844144197, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009319
]⟩

private def group13_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716604983, group13_pathWords7, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords7.checked 17902716604983 = true from checked_of_cells (cells := group13_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, none, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, none, some w1319, none, some w1108, none,
  none, some w1334, none, none, none, none, some w1412, none, some w1157, none, none, some w1358,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1974, none, none, some w734, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7758, none, none,
  some w2325, none, some w1499, none, none, some w11234, none, none, none, none, some w4307, none,
  some w6054, none, none, some w11233, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3378, none, none, some w3264, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group13_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 0, 22657143585, 0, 31764026145, 0,
  0, 45506446113, 0, 0, 0, 0, 22657143570, 0, 31764026130,
  0, 0, 45506446098, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819240005, 0, 0, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609650993, 0, 0, 1450722081, 0, 2019902241,
  0, 0, 2844148513, 0, 0, 0, 0, 1450722066, 0,
  2019902226, 0, 0, 2844148498, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2744677957, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group13_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902716609079, group13_pathWords8, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords8.checked 17902716609079 = true from checked_of_cells (cells := group13_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w659, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w5918, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, none,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, none, none, none, some w248, none, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, some w1345, some w326, none, none, none, none,
  none, some w191, some w1974, none, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w1623, some w7984, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2244, some w2205, some w351, none, none, none, none, none, none,
  none, none, some w6065, some w2245, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group13_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 726674195815, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390605398, 45417137238, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2301773159, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 2467448168,
  2735883624, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group13_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902720795159, group13_pathWords9, 3, [6, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords9.checked 17902720795159 = true from checked_of_cells (cells := group13_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w132, none, some w38, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, none, some w1108, none,
  some w80, some w1334, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, some w1499, none, some w2430, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12541, none, some w9142, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2164
]
private def group13_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 508224447265, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 0, 31764026145, 0,
  40926266145, 45506446113, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 2019902241,
  0, 2556773153, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1988301381, 0, 2468644709, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067657
]⟩

private def group13_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902724989495, group13_pathWords10, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords10.checked 17902724989495 = true from checked_of_cells (cells := group13_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w132, none, some w38, some w847, none, none,
  none, some w2, some w136, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1319, none, some w1108, none,
  some w1298, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1974, none, some w3065, some w7430, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w2000, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2203, none, some w2737, none, some w193, some w4320, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12541, none, some w6862, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9146, some w3965, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11176
]
private def group13_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 508224447265, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22657143585, 0, 31764026145, 0,
  39601984545, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31819240005, 0, 39479183205, 45503030373, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503030375, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069921, 0, 1985250081,
  0, 2557891617, 2743489569, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1988301381, 0, 2587391557, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357415, 2838570087,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883913
]⟩

private def group13_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902724997655, group13_pathWords11, 2, [0, 4, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords11.checked 17902724997655 = true from checked_of_cells (cells := group13_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w112, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w8754, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, none, some w1464, some w275, none,
  none, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w1705, none, none, some w2174, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, some w8618, none, none, none, none, none, none, none, none,
  none, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  none, some w1411, some w11101, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, some w5774, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17461, none, none, some w926, none, none, none, none,
  none, none, none, none, none, some w8449
]
private def group13_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 726673938535, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 0, 27792725025, 31768290081, 0,
  0, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31768260900, 0, 0, 45506441508, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 45417126006, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 0, 1703519009, 1985516321,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 2019897636, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022904406, 0, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570343
]⟩

private def group13_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902733378455, group13_pathWords12, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords12.checked 17902733378455 = true from checked_of_cells (cells := group13_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1656, none, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w67, none, none, none, none, none, some w4, some w198, none,
  none, none, none, none, none, none, none, none, some w5, none, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, some w2267, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1464, some w275, none,
  some w1298, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w222, none, some w2894, some w192, none, none, none, none, none, none, none, none,
  some w170, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, some w11101, none, some w772, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, some w1386, some w926, none, none, none, none,
  none, none, none, none, some w2205, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group13_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 509115323425, 0, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249429095, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27792725025, 31768290081, 0,
  39601984545, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 0, 39479171190, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1703519009, 1985516321,
  0, 2557891361, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 2553357398, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 2467448167, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group13_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902741766935, group13_pathWords13, 2, [0, 5, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords13.checked 17902741766935 = true from checked_of_cells (cells := group13_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1421,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1106, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, some w2426, none, none, none, none,
  none, none, none, none, none, some w9114
]
private def group13_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 0,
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
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344932641,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742561, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 1737044260, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044261
]⟩

private def group13_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169588119, group13_pathWords14, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords14.checked 17903169588119 = true from checked_of_cells (cells := group13_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w148, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w1996, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group13_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 581519448625, 0,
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
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group13_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169592087, group13_pathWords15, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group13_pathWords15.checked 17903169592087 = true from checked_of_cells (cells := group13_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w820, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w1239, some w2218, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12468,
  none, none, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w642
]
private def group13_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181811505, 31763634737, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 40922850900, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392737, 0, 0, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group13_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169718935, group13_pathWords16, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group13_pathWords16.checked 17903169718935 = true from checked_of_cells (cells := group13_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w1313, some w188,
  some w1483, some w1469, none, none, some w17, some w121, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1239, some w165, none, none, none, none,
  none, some w191, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w5868,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12468,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group13_pathWords17 : PathTable 10 := ⟨#[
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
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181811505, 32366810145, 36946990113,
  40923190305, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392737, 1450742561, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group13_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169722903, group13_pathWords17, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group13_pathWords17.checked 17903169722903 = true from checked_of_cells (cells := group13_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w2145, some w820, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, none, none, some w246, none, some w456,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1388, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w12468,
  none, none, none, some w17548, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14647, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181811505, 31763634737, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36947060004, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392737, 0, 0, 0,
  2302108961, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2302108964, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group13_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903169782423, group13_pathWords18, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords18.checked 17903169782423 = true from checked_of_cells (cells := group13_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells19 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w134, none, none, none, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w1996, some w162, some w1626, none, none, none, none,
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
  none, none, none, some w25502
]
private def group13_pathWords19 : PathTable 10 := ⟨#[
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
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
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
  2837730168
]⟩

private def group13_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903170241303, group13_pathWords19, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords19.checked 17903170241303 = true from checked_of_cells (cells := group13_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1313, some w188,
  some w79, some w41, none, none, some w17, some w121, some w15, none, some w254, none, none, some w456,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1345, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9093,
  some w1106, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group13_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 0,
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
  0, 0, 43914847554, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39479440980, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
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

private def group13_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173786135, group13_pathWords20, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group13_pathWords20.checked 17903173786135 = true from checked_of_cells (cells := group13_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w659, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1973, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w343, some w2218, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w159, some w23, none, some w1949, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, none, some w751, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2661, none, some w1198,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group13_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 581519448625, 0,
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
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763630385, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41390601812, 43914847524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 0,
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

private def group13_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173845655, group13_pathWords21, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group13_pathWords21.checked 17903173845655 = true from checked_of_cells (cells := group13_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w121, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, some w282, some w1603, none, none, none, none, none, none,
  some w222, some w23, some w2216, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w347, some w1485,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8379,
  none, none, none, some w2067, none, some w11212, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w10083,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17889
]
private def group13_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 0,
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
  0, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 41390606181, 45417138021, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41394907254, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161398049, 0, 0, 0,
  2309182497, 0, 2838849313, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2838849316, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838849320
]⟩

private def group13_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903173845783, group13_pathWords22, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group13_pathWords22.checked 17903173845783 = true from checked_of_cells (cells := group13_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w107, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, some w1973, some w1324,
  some w418, some w1469, none, none, some w17, some w121, some w15, some w303, none, some w246, none, some w456,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, some w2294, some w1921, some w2083, none, none, none, none,
  none, some w191, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1376, some w6526,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w11127, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7286
]
private def group13_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 591152960545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 31763630385, 36833743905,
  41397146657, 45423678497, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36947060034, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 36810487380, 40837019220, 45400421972, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45423678504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2302104609, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2742441000
]⟩

private def group13_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903174435351, group13_pathWords23, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords23.checked 17903174435351 = true from checked_of_cells (cells := group13_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1421,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, none, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group13_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344932641,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group13_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177974679, group13_pathWords24, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords24.checked 17903177974679 = true from checked_of_cells (cells := group13_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1421,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w191, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1966, some w2739, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group13_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36344932641,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376,
  2838570616, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group13_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177976599, group13_pathWords25, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords25.checked 17903177976599 = true from checked_of_cells (cells := group13_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, some w422, some w453, some w354, some w2405, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, some w2310,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10106, some w691, some w116, some w14, none, some w3063, none,
  some w2893, some w11601, none, none, some w613, some w121, some w15, none, some w3159, some w607, some w2815, some w3072,
  none, none, none, some w134, some w2882, none, some w2889, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1643, some w2676, some w1849, some w546, none, none, none, none,
  none, some w773, some w86, some w10210, some w564, some w1274, none, none, none, none, none, none,
  some w832, some w90, none, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w10342,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w23374, none, some w295,
  none, none, none, none, none, some w244, none, none, none, some w1498, none, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4762
]
private def group13_pathWords26 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 581492613445, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 0, 32365569345, 0,
  39250781505, 45424796993, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32366810130,
  36946990098, 39601984530, 45503370258, 0, 0, 0, 18630611475, 22568077155, 0,
  32365430115, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32365426260, 36343288340, 39212054100, 45507555860, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36343193925, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45400479288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696476993, 0, 1164411681, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222228
]⟩

private def group13_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177978383, group13_pathWords26, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group13_pathWords26.checked 17903177978383 = true from checked_of_cells (cells := group13_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w148, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w121, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1643, some w1996, some w162, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w8617,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w10004, some w12567, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14646, none, some w17879, none, none, none, none, none, none,
  none, none, none, some w11211
]
private def group13_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 581519448625, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32365426260, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45403682424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2022921249,
  2271433761, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300859239, 0, 2837730151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837730872
]⟩

private def group13_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177978647, group13_pathWords27, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group13_pathWords27.checked 17903177978647 = true from checked_of_cells (cells := group13_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w188,
  some w1298, some w1404, none, none, some w17, some w121, some w15, none, some w254, none, some w267, some w1852,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1481, some w266, some w1849, some w165, none, none, none, none,
  none, some w191, some w21, some w1872, some w160, some w475, none, none, none, none, none, none,
  some w222, some w23, none, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group13_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36946990113,
  39601984545, 45503370273, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32366470740, 36946650708, 39212054100, 45507555620, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36343288389, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group13_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903177980439, group13_pathWords28, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group13_pathWords28.checked 17903177980439 = true from checked_of_cells (cells := group13_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w2334, some w2122,
  some w1298, some w283, none, none, some w17, some w121, some w15, none, none, none, some w267, some w1852,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w156, some w22, some w352, some w1285, some w1555, some w6965, none, none, none, none,
  none, some w146, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w751, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6066, some w1581, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group13_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 31763634225, 36344965425,
  39601984545, 43896951841, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 41398265154, 45424796994, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211880740,
  27793174820, 32373936724, 36827199060, 41398265124, 45424796964, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271560241, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467452536,
  2735887992, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group13_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903178039959, group13_pathWords29, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords29.checked 17903178039959 = true from checked_of_cells (cells := group13_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w148, some w38, some w847, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w281, some w1575,
  some w1298, some w141, none, none, some w17, some w121, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w191, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w222, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2067, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17714, some w25509, none, none, none, none, none, none, none, none,
  none, some w11191
]
private def group13_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581519448625, 662372242465,
  726796751905, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 32373953569, 36946929441,
  39601984545, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2309182497, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587181688,
  2837931320, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740201353
]⟩

private def group13_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903178040087, group13_pathWords30, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords30.checked 17903178040087 = true from checked_of_cells (cells := group13_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, some w845, some w1111, some w453, some w354, some w2405, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, some w598, some w2622, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, some w10106, some w691, some w116, some w14, none, none, none,
  some w2893, some w11601, none, none, some w613, some w121, some w15, some w5249, some w11357, some w4158, some w2815, some w771,
  none, none, none, some w134, some w3058, some w2746, some w4780, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w4595, some w3999, some w4623, none, none, none, none,
  none, some w773, some w86, some w958, some w1057, some w9395, none, none, none, none, none, none,
  some w832, some w90, some w9335, some w679, none, none, none, none, none, none, none, some w870,
  some w657, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14618, some w17609, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11140
]
private def group13_pathWords31 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 434890119730, 508217039410, 581519358610,
  662372242450, 726796751890, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 662265427540, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11065058625, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  39250781505, 45424796993, 0, 0, 15442793490, 18630611730, 23211909906, 27180632370, 31763564850,
  36344959890, 39601984530, 43896951826, 0, 0, 0, 18630611475, 23211354531, 27180632355,
  31763564835, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36828182100, 40854713940, 45418116692, 0, 0, 0, 0,
  0, 27792712005, 32373940549, 36946712421, 41391589221, 45402845509, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 39250760790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 40854701415, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2200008276, 2468443732, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392
]⟩

private def group13_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903180104207, group13_pathWords31, 3, [1, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords31.checked 17903180104207 = true from checked_of_cells (cells := group13_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, some w464, none, none,
  some w26, some w2, some w10384, some w845, some w131, some w453, none, some w50, none, none, none, none,
  some w2687, some w15550, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w311, none, some w135, none, none, none, none, none, some w31, none, none,
  some w650, some w19878, none, none, none, none, none, none, some w34, none, some w5909, some w2618,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w5358, some w15741, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w245, some w3660, none,
  none, none, none, none, some w18030, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, some w134, some w18195, some w2746, some w1742, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w2980, some w928, some w4014, none, none, none, none,
  none, some w992, some w86, some w958, some w7956, some w5583, none, none, none, none, none, none,
  some w1022, some w90, some w18796, some w9382, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w15257, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9989, none, none, none, some w25101, none, none,
  none, none, none, none, none, none, none, some w1738
]
private def group13_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 371267770930, 434890119730, 508224447250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 435007072675, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 700776191845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265365590, 700776387670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 726438208840, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27188110113, 31764025905, 0,
  0, 0, 0, 0, 13277415570, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23204235555, 27180632355,
  31764025875, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36812453460, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 41391585349, 43798524229, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39243449430, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243441480, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040197, 0, 0, 0, 2736879685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2837648470
]⟩

private def group13_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902112653839, group13_pathWords32, 3, [4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group13_pathWords32.checked 17902112653839 = true from checked_of_cells (cells := group13_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1855, none, some w148, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1094,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1971, some w275, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, some w2168, some w289, none, none, some w456,
  none, none, none, some w134, none, some w2596, none, some w324, some w16, some w333, none, none,
  none, none, some w156, some w10150, some w1705, none, none, some w474, none, none, none, none,
  none, some w191, some w21, none, none, some w588, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17371, none, some w751, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5508
]
private def group13_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617366065, 0, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 726673938550, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27741758241, 31768290081, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27741758226, 31768290066,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 0, 27788585379,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27741729060, 31768260900, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733858081, 0,
  2271560241, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570072
]⟩

private def group13_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903203664407, group13_pathWords33, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group13_pathWords33.checked 17903203664407 = true from checked_of_cells (cells := group13_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w1680, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, some w8726, some w19924, none, none,
  none, none, none, none, none, none, some w1512, some w7021, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1319, none, some w10183, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, some w484, none, none, some w2218, none, none, none, none,
  none, none, some w1945, none, none, some w10336, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10343, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w9102, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14522, none, some w7263, none, none, some w1198,
  none, none, none, none, none, none, some w24051, none, none, some w11240, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group13_pathWords34 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 662249490055, 726673999495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 726673999480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22657143585, 0, 32318433585, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 31819706660, 0, 0, 43914847524, 0, 0, 0, 0,
  0, 0, 31819706661, 0, 0, 43914847269, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417124967, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1416139553, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451831588, 0, 1988702500, 0, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 1988702501, 0, 0, 2844222501, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group13_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236702871, group13_pathWords34, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords34.checked 17903236702871 = true from checked_of_cells (cells := group13_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2612, some w148, none, some w117, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  none, some w1680, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1594, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w116, some w1319, none, some w10183, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, some w484, none, none, some w474, none, none, none, none,
  none, none, some w1974, none, none, some w2989, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w187, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4533,
  some w9102, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14522, none, some w7263, none, none, some w5226,
  none, none, none, none, none, none, some w3378, none, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3965
]
private def group13_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517094939185, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 726673938055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611745, 22657143585, 0, 32318433585, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 31819240005, 0, 0, 43914846789, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164481313, 1416139553, 0, 1988731681,
  0, 0, 2844152865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1451831588, 0, 1988702500, 0, 0, 2744677924, 0, 0, 0,
  0, 0, 0, 2022904389, 0, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2838570087
]⟩

private def group13_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903236704791, group13_pathWords35, 2, [0, 3, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords35.checked 17903236704791 = true from checked_of_cells (cells := group13_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3180, none, some w132, some w148, none, some w117, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w198, none,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w1679, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w245, some w1108, some w2122,
  some w79, some w41, none, none, some w17, some w121, some w15, some w258, some w1157, none, none, some w456,
  none, none, none, some w134, some w4990, none, some w1742, some w324, some w16, some w392, none, none,
  none, none, some w156, some w22, some w484, none, none, some w474, none, none, none, none,
  none, some w191, some w1974, none, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w348, some w1648,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w850, none, none, some w1918, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group13_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384818225, 0, 508224447265, 581519448625, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27188110113, 31764026145, 36344965425,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27188110098, 31764026130,
  0, 0, 43914847554, 0, 0, 0, 18630611475, 23211551139, 0,
  31764025875, 36344965539, 40926265875, 45506445843, 0, 0, 0, 0, 23211880740,
  27793174820, 31819706660, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792708165, 31819240005, 0, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45417121128,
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

private def group13_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903253471767, group13_pathWords36, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group13_pathWords36.checked 17903253471767 = true from checked_of_cells (cells := group13_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, none, some w59, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, none, some w422, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w1790, some w1444, some w1765,
  some w1980, some w1772, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2391, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17617, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4553
]
private def group13_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 0, 517983327265, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 0, 517983327250, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 27189080865, 32367797025, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630613554, 22708445970, 27189080850, 32367797010,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2488693522, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559497
]⟩

private def group13_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903714980383, group13_pathWords37, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords37.checked 17903714980383 = true from checked_of_cells (cells := group13_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, some w38, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, some w69, some w354, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w1597, some w3389, some w1444, some w188,
  some w1646, some w1404, none, none, some w17, some w51, some w1616, some w5529, some w1465, some w607, some w1621, some w3072,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, none, some w1923, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w1999,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17312, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group13_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 662372242465,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 581519909650,
  662372242450, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22708445985, 26752873505, 32367797025, 36946990113,
  40924177185, 45503370273, 0, 0, 15729124674, 18630613554, 22708445970, 26752873490, 32367797010,
  36946990098, 40924177170, 45503370258, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1446540306, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group13_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715111455, group13_pathWords38, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords38.checked 17903715111455 = true from checked_of_cells (cells := group13_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  some w26, some w2, some w5057, some w83, none, some w69, some w354, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, some w4439, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w7315, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w51, some w7314, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2391, some w7393, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7774, some w6390,
  none, none, none, some w17901, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261, none, none, none, some w2069, none, none,
  none, none, none, none, none, none, none, some w3966
]
private def group13_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 251665994770, 298089816850, 371384292370, 434991899410, 0, 581519909650,
  662372242450, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 728049469285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23207707425, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630613554, 23207707410, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36844943205, 40854701925, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1419277074, 1699185426,
  0, 0, 0, 2840036114, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 0, 0, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939926
]⟩

private def group13_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715238431, group13_pathWords39, 3, [1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group13_pathWords39.checked 17903715238431 = true from checked_of_cells (cells := group13_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w70, some w38, some w208, none, none,
  none, some w2, none, some w83, none, some w69, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w1790, some w1444, some w1765,
  some w1646, some w1772, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w1621, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2391, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w1703, none, none, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w6881
]
private def group13_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 581519909665, 662372242465,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708445985, 27189080865, 32367797025, 36848431905,
  40924177185, 45438366497, 0, 0, 15729124674, 18630613554, 22708445970, 27189080850, 32367797010,
  36848431890, 40924177170, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1699185441, 0,
  0, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844213814
]⟩

private def group13_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903715242519, group13_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords40.checked 17903715242519 = true from checked_of_cells (cells := group13_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w132, some w70, none, some w1516, none, none,
  none, some w2, some w1227, none, some w131, some w69, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w1597, some w1790, some w1444, some w1765,
  some w2023, some w1750, none, none, some w17, some w51, some w1616, some w1762, some w1465, some w1743, some w2298, some w1749,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2391, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w1999,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, none, some w3814, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1539
]
private def group13_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 508224447265, 581519909665, 0,
  728069731105, 0, 0, 0, 298089816850, 371385279250, 0, 508224447250, 581519909650,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22708445985, 27189080865, 32367797025, 36848431905,
  40874963745, 45504357153, 0, 0, 15729124674, 18630613554, 22708445970, 27189080850, 32367797010,
  36848431890, 40874963730, 45504357138, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45434877560,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 0, 2839896850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209733
]⟩

private def group13_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903723368983, group13_pathWords41, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords41.checked 17903723368983 = true from checked_of_cells (cells := group13_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w8085, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, some w129, some w91,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w4661, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w12753, some w414, some w12804, some w14, some w1790, some w320, some w1765,
  some w418, some w1772, none, none, some w17, some w12803, some w15, some w1762, some w328, some w1743, none, some w1748,
  none, none, none, none, some w280, some w12867, some w2599, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w2679, some w10364, none, none, none, none,
  none, some w87, some w21, some w2391, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w2606, none, none, none, none, none, none, none, none, some w13074, some w15455,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, none, none, some w25572, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14775
]
private def group13_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  702065185825, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726958044760, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9823414065, 15729120289, 19735671585, 23211909921, 27189080865, 31764095777, 36848431905,
  41397146657, 45438366497, 0, 0, 15729124674, 19735671570, 23211909906, 27189080850, 31764095762,
  36848431890, 0, 45438366482, 0, 0, 0, 0, 23211885075, 27741733395,
  31768265235, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 40892838180, 45505524004, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36844943205, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 39763277400, 45435024984,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  0, 0, 2839900961, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2742588502
]⟩

private def group13_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903740666391, group13_pathWords42, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords42.checked 17903740666391 = true from checked_of_cells (cells := group13_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w597, some w1, some w3, some w1799, some w299, some w5613, some w70, none, some w11, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, some w129, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w1279, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w10105, some w414, some w274, some w14, some w2972, some w320, some w2810,
  some w79, some w41, none, none, some w17, some w273, some w15, some w2971, some w328, some w2752, none, none,
  none, none, none, none, some w280, some w12867, some w2599, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, some w1168, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w4009, none, none, none, none, none, none, none, some w286,
  some w35, some w10316, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, some w23361, none, none,
  none, some w1917, none, some w6401, none, none, none, none, none, none, none, some w3376,
  none, some w10013, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group13_pathWords43 : PathTable 10 := ⟨#[
  0, 173783947825, 251665994785, 298089816865, 371382852145, 444617827105, 508284934705, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10860403249, 15729120289, 18648507169, 23211909921, 27737563937, 31764095777, 36327498529,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27737563922, 31764095762,
  36327498514, 0, 0, 0, 0, 0, 0, 23211885075, 27741733395,
  31768265235, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774415959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 676633137, 0, 0, 0, 1699324705, 0,
  2236195617, 0, 0, 0, 0, 0, 0, 0, 1699324690,
  0, 2236195602, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group13_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903744729623, group13_pathWords43, 3, [0, 1, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group13_pathWords43.checked 17903744729623 = true from checked_of_cells (cells := group13_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w6189, none, some w1984, some w70, none, some w616, none, none,
  none, some w2, none, none, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, none,
  none, none, some w62, some w907, none, none, none, none, none, some w8020, none, none,
  none, none, none, none, none, none, none, none, some w8032, none, none, none,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w14946, some w1597, some w12854, some w1444, some w2541,
  some w1980, some w29805, none, none, some w4767, some w51, some w1616, none, some w1465, some w903, some w1997, some w3689,
  none, none, none, some w134, none, none, some w2289, some w1574, some w4799, some w10351, none, none,
  none, none, some w14975, some w11331, some w1643, none, some w584, some w9402, none, none, none, none,
  none, some w15029, some w18419, some w15174, some w282, some w19116, none, none, none, none, none, none,
  some w15094, some w7898, none, some w4009, none, none, none, none, none, none, none, some w15148,
  some w28343, some w2346, none, none, none, none, none, none, none, none, none, some w11604,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9996, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17496, none, some w2873, none, none, none, none, none, none,
  none, none, none, some w12712
]
private def group13_pathWords44 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 363364513825, 0, 508225533985, 581519909665, 0,
  727013884705, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 19767130145, 22708445985, 27189196833, 32367797025, 36344992305,
  39819117345, 45438351393, 0, 0, 15724799874, 18630613554, 22708445970, 0, 32367797010,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 0, 0,
  31764087315, 36344992275, 39819117075, 45438367779, 0, 0, 0, 0, 23211479700,
  27785247380, 32365426260, 0, 41392043604, 45501986388, 0, 0, 0, 0,
  0, 27786291525, 31726930245, 36342671685, 41390606181, 43863517509, 0, 0, 0,
  0, 0, 0, 32263803990, 34917225558, 0, 43774415958, 0, 0,
  0, 0, 0, 0, 0, 35184526695, 39818826375, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438349608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985255457,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2200520039, 0, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896872
]⟩

private def group13_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904255914503, group13_pathWords44, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group13_pathWords44.checked 17904255914503 = true from checked_of_cells (cells := group13_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w6976, some w84, some w1984, some w70, none, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, none,
  none, none, some w62, some w907, none, none, none, none, none, some w8020, none, some w15613,
  none, some w6222, none, none, none, none, none, none, some w8032, none, some w260, some w6226,
  none, none, none, none, none, none, none, some w8045, none, some w1279, none, none,
  none, none, none, none, none, none, none, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w7315, some w12854, some w1995, some w2541,
  some w1980, some w5048, none, none, some w4767, some w51, some w7314, some w692, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w12821, some w1311, some w2289, some w1574, some w4799, some w10351, none, none,
  none, none, some w14975, some w11331, none, none, some w584, some w326, none, none, none, none,
  none, some w15029, some w9260, some w27538, some w1922, some w7425, none, none, none, none, none, none,
  some w15094, some w7898, some w3288, some w3411, none, none, none, none, none, none, none, some w15148,
  none, some w2346, none, none, none, none, none, none, none, none, none, some w13182,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, none, none, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12662
]
private def group13_pathWords45 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371323451425, 434991899425, 508225533985, 581519909665, 0,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  0, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444563958085, 0, 558675609445, 0, 700390655845, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 662249698390, 726406820950, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 700390655335, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23207707425, 27189196833, 31764087585, 36344992305,
  39819117345, 45438367777, 0, 0, 15724799874, 18630613554, 23207707410, 27186993714, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23207707155, 27186991635,
  31764087315, 36344992275, 39819117075, 45438367779, 0, 0, 0, 0, 23211479700,
  27785247380, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27786291525, 32247097669, 35184527205, 41390606149, 45400426309, 0, 0, 0,
  0, 0, 0, 32263803990, 34917225558, 41392043094, 43774407766, 0, 0,
  0, 0, 0, 0, 0, 35184526695, 0, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43798255224,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  0, 0, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737337430
]⟩

private def group13_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904256172551, group13_pathWords45, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords45.checked 17904256172551 = true from checked_of_cells (cells := group13_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w6189, some w299, some w30877, some w70, none, some w1912, none, none,
  none, some w2, none, some w298, none, some w69, none, some w1911, none, none, none, none,
  none, none, none, none, none, some w1547, none, none, none, none, some w8009, none,
  some w15584, none, some w62, some w135, none, none, none, none, none, some w8020, none, none,
  none, none, none, none, none, none, none, none, some w8032, none, none, some w7499,
  none, none, none, none, none, none, none, some w8045, none, some w8088, none, none,
  none, none, none, none, none, none, none, some w1381, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, some w18007, some w18041, some w26299, some w1597, some w26630, some w1444, some w2541,
  some w11469, some w5048, none, none, some w4767, some w51, some w1616, some w6112, some w1465, some w903, some w11468, some w15458,
  none, none, none, some w134, none, some w6904, some w2289, some w1574, some w4799, some w10351, none, none,
  none, none, some w26541, some w15015, some w1643, none, some w584, some w9402, none, none, none, none,
  none, some w11333, some w18419, some w15174, some w282, some w19116, none, none, none, none, none, none,
  some w18475, some w7898, none, some w29812, none, none, none, none, none, none, none, some w18558,
  some w28358, some w29813, none, none, none, none, none, none, none, none, none, some w11604,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w9996, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24225, none, some w2873, none, none, none, none, none, none,
  none, none, none, some w12712
]
private def group13_pathWords46 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 363364513825, 444617827105, 507788941345, 581519909665, 0,
  727015973665, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727015973650, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727013884435, 0, 0, 0, 0, 371382631060, 0,
  508284713620, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444563958085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 515953562710, 0, 0, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 558675608935, 0, 727015625575, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078759985, 14621690145, 19767121953, 22708445985, 26752604193, 32367797025, 36344992305,
  39821206305, 45438367777, 0, 0, 15724799874, 18630613554, 22708445970, 27788614194, 32367797010,
  36344994354, 39821206290, 45438498354, 0, 0, 0, 18630611475, 0, 27788612115,
  31764087315, 36344992275, 39819117075, 45438367779, 0, 0, 0, 0, 23746253460,
  27248376468, 32365426260, 0, 41392043604, 45501986388, 0, 0, 0, 0,
  0, 27785406789, 31726930245, 36342671685, 41390606181, 43863517509, 0, 0, 0,
  0, 0, 0, 32300933430, 34917225558, 0, 45438476598, 0, 0,
  0, 0, 0, 0, 0, 35778597735, 39820858215, 45438477159, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45438349608,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985255457,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2236162919, 0, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839896872
]⟩

private def group13_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904281080327, group13_pathWords46, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group13_pathWords46.checked 17904281080327 = true from checked_of_cells (cells := group13_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w299, some w3187, some w70, some w38, some w616, none, none,
  none, some w2, none, some w298, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w907, none, none, none, none, none, some w4, none, none,
  none, some w1331, none, none, none, none, none, none, some w5, none, some w129, some w7499,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6436, some w6437, some w291, some w14, some w18292, some w1995, some w2541,
  some w1980, some w283, none, none, some w17, some w51, some w15, some w6112, some w2119, some w903, some w1997, some w3689,
  none, none, none, some w134, some w280, some w6904, some w2599, some w1574, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w1849, some w2900, none, none, none, none,
  none, some w87, some w21, none, some w4170, some w1851, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9108, none, none, none, some w10085, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group13_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 444617827105, 508286374945, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 700391381110, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11078629425, 15156463905, 18630611505, 23211909921, 27250037793, 31764087585, 36344992305,
  39819117345, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27788614194, 31764087570,
  36344994354, 39819117330, 45438367794, 0, 0, 0, 18630611475, 23211885075, 27788612115,
  31768265235, 36344992275, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 39212054100, 45402846804, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 39763281765, 45400426341, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699316513, 0,
  0, 0, 2839905057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group13_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904285270551, group13_pathWords47, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords47.checked 17904285270551 = true from checked_of_cells (cells := group13_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w70, none, some w13, none, none,
  none, some w2, none, some w83, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w1790, some w320, some w1765,
  some w80, some w1772, none, none, some w17, some w121, some w1174, some w1762, some w328, some w1743, some w85, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2391, some w896, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w5210, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w1539, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group13_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27189080865, 31764095777, 36848431905,
  40926266145, 45438366497, 0, 0, 15729124674, 18630611730, 23211885330, 27189080850, 31764095762,
  36848431890, 40926266130, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36844943205, 41390589797, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1737048865, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2844209733, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group13_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780591671, group13_pathWords48, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords48.checked 17904780591671 = true from checked_of_cells (cells := group13_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w70, none, some w13, none, none,
  none, some w2, none, none, none, some w69, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, none, some w2230,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w1156, some w7867, some w320, some w1323,
  some w80, some w973, none, none, some w17, some w121, some w1174, some w7866, some w328, some w1333, some w85, some w993,
  none, none, none, none, some w280, some w2595, none, none, some w16, some w333, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12505, some w5210, none, none, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w3511, none, none, none, some w5504, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group13_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 581519909665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211885345, 27238417185, 31764095777, 36344992545,
  40926266145, 45507494689, 0, 0, 15729124674, 18630611730, 23211885330, 27238417170, 31764095762,
  36344992530, 40926266130, 45507494674, 0, 0, 0, 0, 23211885075, 27238416915,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1468613409, 1737048865, 0,
  0, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737044549, 0, 0, 0, 2739504997, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group13_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904780722743, group13_pathWords49, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group13_pathWords49.checked 17904780722743 = true from checked_of_cells (cells := group13_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1027, some w84, none, some w70, some w38, some w616, none, none,
  none, some w2, none, some w83, none, some w69, none, some w615, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w7315, some w1790, some w1995, some w1765,
  some w1980, some w1772, none, none, some w17, some w121, some w7314, some w1762, some w2119, some w1743, some w1997, some w1748,
  none, none, none, none, some w280, none, none, none, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w2391, some w2392, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w192, none, none, none, none, none, none, none, some w272,
  some w170, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5482, some w1703, none, none, none, some w8452, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w926
]
private def group13_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371384292385, 434991899425, 0, 581519909665, 662372242465,
  727013884705, 0, 0, 0, 298089816850, 0, 434991899410, 0, 581519909650,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23207707425, 27189080865, 31764087585, 36848431905,
  39819117345, 45438366497, 0, 0, 15729124674, 18630611730, 23207707410, 27189080850, 31764087570,
  36848431890, 39819117330, 45438366482, 0, 0, 0, 0, 23211885075, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36844943205, 40853718885, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 40853718375, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1419277089, 1699185441, 0,
  0, 0, 2840036129, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2838570070
]⟩

private def group13_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904788980247, group13_pathWords50, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords50.checked 17904788980247 = true from checked_of_cells (cells := group13_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w299, none, some w70, none, some w117, none, none,
  none, some w2, none, some w298, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w185, some w129, some w2230,
  none, none, none, none, none, none, none, some w6, none, some w888, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w6906, some w320, some w1323,
  some w79, some w41, none, none, some w17, some w121, some w15, some w6905, some w328, some w1333, none, some w456,
  none, none, none, none, some w280, some w12867, some w2599, none, some w16, some w333, none, none,
  none, none, some w156, some w10150, some w1705, none, none, none, none, none, none, none,
  none, some w191, some w21, none, none, some w1168, none, none, none, none, none, none,
  some w222, some w23, some w1250, some w4013, none, none, none, none, none, none, none, some w286,
  some w35, some w19064, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12521, none, some w10014, none, some w1671, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5508
]
private def group13_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444617827105, 0, 581519909665, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 444617827090, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 700386477910, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386477415, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27788612385, 31764095777, 36344992545,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27788612370, 31764095762,
  36344992530, 0, 43914847554, 0, 0, 0, 0, 23211885075, 27741733395,
  31768265235, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23211880740,
  27741729060, 31768260900, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390589302, 43793352534, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43774154839, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1733595937, 0,
  2270466849, 0, 2844218401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570072
]⟩

private def group13_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17904814277143, group13_pathWords51, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords51.checked 17904814277143 = true from checked_of_cells (cells := group13_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w8047, none, some w32603, none, none,
  none, some w2, some w136, none, none, some w8046, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w211, some w13368,
  none, some w1913, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w13442, none, none,
  none, none, none, none, none, none, some w8, some w32858, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25790, none, some w26233, some w14, none, none, some w18685,
  none, none, none, none, none, some w26232, some w15, none, none, some w27966, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, none, some w2812, none, none, none, none, none, none,
  none, none, none, some w871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12444, none, some w3507,
  some w17339, none, none, some w4543, none, none, none, none, none, some w17267, some w829, none,
  none, some w12580, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23779, none, none, some w8419, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group13_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  702102725665, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581500484245, 0, 728117617765, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386269575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727296643960, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9770207025, 0, 18884358945, 23211909921, 0, 0, 36864160545,
  0, 0, 0, 0, 0, 18884358930, 23211909906, 0, 0,
  36864160530, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 0, 36866306340, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609847089, 0, 1167618849, 1502045217, 0, 0,
  2304144161, 0, 0, 0, 0, 0, 1167618834, 1450744370, 0,
  0, 2304144146, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1502032164, 0, 0, 2304144164, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group13_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905854079511, group13_pathWords52, 2, [0, 1, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords52.checked 17905854079511 = true from checked_of_cells (cells := group13_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w30100, some w30171, some w3, some w137, none, none, some w8047, none, some w32854, none, none,
  none, some w2, some w136, none, none, some w8046, none, none, none, none, none, none,
  none, none, none, none, none, some w32853, none, none, none, none, some w30481, some w4192,
  some w31009, some w97, some w62, some w32463, none, none, none, none, none, none, none, some w1176,
  some w1101, none, none, none, none, none, none, none, some w31008, some w31308, none, some w32462,
  none, none, none, none, none, none, none, some w31231, none, some w32470, none, none,
  none, none, none, none, none, none, none, some w32456, none, none, none, none,
  none, none, none, none, none, some w32465, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w18312, some w27292, some w407, none, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27054, some w27526, none, some w29141, none, none, none, none, none, none, none, some w27533,
  none, some w29262, none, none, none, none, none, none, none, none, none, some w29240,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w23864, some w23945, some w17490, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23949, some w24202, none, some w25132, none, none, none, none,
  none, none, none, some w14617, none, some w25133, none, none, none, none, none, none,
  none, none, none, some w25583
]
private def group13_pathWords53 : PathTable 10 := ⟨#[
  0, 173782964785, 251612526625, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  727265542705, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727265542675, 0, 0, 0, 0, 384987989860, 444563958100,
  515953562980, 591146415700, 662249698900, 700389561700, 0, 0, 0, 0, 0,
  0, 0, 591146415685, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 515953562950, 580378072390, 0, 700389561670, 0, 0, 0,
  0, 0, 0, 0, 558675612775, 0, 700390659175, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 700389410200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27683694932, 32247097684, 36946736724, 0, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 30622258502, 34917225798, 0, 43774416198, 0, 0,
  0, 0, 0, 0, 0, 34958038119, 0, 43797533799, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43796284824,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1730390356, 1913891156, 2182326612, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1916441926, 2184877382, 0, 2737345862, 0,
  0, 0, 0, 0, 0, 0, 2184877415, 0, 2737345895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840880936
]⟩

private def group13_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858208263, group13_pathWords53, 2, [3, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords53.checked 17905858208263 = true from checked_of_cells (cells := group13_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w6111, some w820, some w350,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w134, none, some w368, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w3392, some w622, some w2812, some w343, some w2901, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w234, some w2681,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, some w6047, none, none, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group13_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27710280737, 31763634737, 36345324321,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27271835940, 31769375012, 36866306340, 41390601812, 45456240932, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 1704489761, 0,
  0, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group13_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906391007895, group13_pathWords54, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords54.checked 17906391007895 = true from checked_of_cells (cells := group13_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w3398, some w350,
  some w80, some w141, none, none, some w17, some w121, some w15, some w1043, none, some w360, some w85, some w142,
  none, none, none, none, none, some w368, none, none, some w16, some w92, none, none,
  none, none, some w156, some w3272, some w622, some w2812, some w162, some w2901, none, none, none, none,
  none, some w191, some w21, none, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w523, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w250, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7826
]
private def group13_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 31769375777, 36345324321,
  40926266145, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 0,
  36345324306, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27792847140, 31769375012, 36866306340, 40926261540, 45456240932, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 45453808504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1167618849, 0, 0, 0,
  2271560481, 0, 2841015073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840863608
]⟩

private def group13_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927813431, group13_pathWords55, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group13_pathWords55.checked 17906927813431 = true from checked_of_cells (cells := group13_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells56 : List (Option (WordWitness 10)) := [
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
  none, some w191, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w222, some w23, some w181, some w1195, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w2681,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3507,
  none, none, none, some w4543, none, some w3266, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25578
]
private def group13_pathWords56 : PathTable 10 := ⟨#[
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
  0, 27792708165, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 40922850390, 45507285846, 0, 0,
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
  2840793720
]⟩

private def group13_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927878935, group13_pathWords56, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords56.checked 17906927878935 = true from checked_of_cells (cells := group13_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w8047, none, some w117, none, none,
  none, some w2, some w136, none, none, some w8046, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w211, some w13368,
  none, some w19852, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w13442, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, none, some w116, some w1319, none, none, some w27753,
  none, none, none, none, none, some w121, some w1412, none, none, some w27752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w156, none, none, some w2336, none, none, none, none, none, none,
  none, none, none, some w871, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4529, none, some w3508,
  some w1106, none, none, some w5492, none, none, none, none, none, some w7770, some w1840, none,
  none, some w8412, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1916, none, none, some w8413, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group13_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  702637560865, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581500484245, 0, 700386277525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386269575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 0, 18630611745, 22657143585, 0, 0, 36344009505,
  0, 0, 0, 0, 0, 18630611730, 22657143570, 0, 0,
  36344009490, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211880740,
  0, 0, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36946650213, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610765105, 0, 1182307105, 1450742561, 0, 0,
  2271580961, 0, 0, 0, 0, 0, 1182307090, 1450742546, 0,
  0, 2271580946, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742564, 0, 0, 2271580964, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group13_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17906927690263, group13_pathWords57, 2, [0, 1, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group13_pathWords57.checked 17906927690263 = true from checked_of_cells (cells := group13_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w70, none, some w11, none, none,
  none, some w2, some w136, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w211, some w13368,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w13442, none, none,
  none, none, none, none, none, none, some w8, some w2404, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1233, some w320, some w3536,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w328, some w3535, none, none,
  none, none, none, none, some w18232, some w368, some w18489, some w3403, some w16, some w445, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w871, none, some w1168, none, none, none, none, none, none,
  some w321, some w23, none, some w918, none, none, none, none, none, none, none, some w376,
  some w35, some w5040, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11122, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2589
]
private def group13_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581500484245, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386269575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386465400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27792851505, 31764095777, 36344275745,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31764095762,
  36344275730, 0, 0, 0, 0, 0, 0, 24032723475, 27792851475,
  32368902675, 36345299475, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774154087, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271581217, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883896
]⟩

private def group13_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17908001432087, group13_pathWords58, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords58.checked 17908001432087 = true from checked_of_cells (cells := group13_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells59 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w250, none, some w1537, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4972, none, some w17914,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group13_pathWords59 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271560481, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271847204, 0, 2842108212, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group13_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973111, group13_pathWords59, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group13_pathWords59.checked 17910148973111 = true from checked_of_cells (cells := group13_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w182, some w2308, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, some w97, some w62, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4137, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w3970, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w5858, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w4972, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17491
]
private def group13_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 434906896945, 516005730865, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 591146415700, 662249698900, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700465, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22591007139, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2182326631
]⟩

private def group13_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153167383, group13_pathWords60, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group13_pathWords60.checked 17910153167383 = true from checked_of_cells (cells := group13_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w1039, none, some w801, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w319, none, some w297, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w503, some w2214, some w165, none, none, none, none,
  none, some w146, some w2078, some w1819, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, some w1296, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8407, some w4972, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group13_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 0,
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
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36349554980, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32369742405, 36349554981, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  2271847201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023108900, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group13_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685784727, group13_pathWords61, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group13_pathWords61.checked 17910685784727 = true from checked_of_cells (cells := group13_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w646, some w990, some w38, some w3889, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26160, some w14, some w4777, some w11364, some w2809,
  some w10262, some w141, none, none, some w17, some w51, some w15, some w373, some w4152, some w2756, some w267, some w142,
  none, none, none, some w134, some w319, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w2257,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w4313, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17434, none, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group13_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 516379005985, 581592896545, 662372242465,
  727586133025, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18581252385, 23211909921, 27792655665, 31834985505, 35342668833,
  40391365665, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32273687874,
  36349556034, 41398265154, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2023117601,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989685540, 0, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group13_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910694169367, group13_pathWords62, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group13_pathWords62.checked 17910694169367 = true from checked_of_cells (cells := group13_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group13_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, some w1103, none, none, none, none,
  none, none, none, some w874, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w13449, none, none, none, none, none, some w4, none, some w68,
  none, some w5630, none, none, none, none, none, none, some w5, none, none, some w4865,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w19862, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1739, some w4137, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w1268, some w683, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w5243, some w6110, some w297, some w27654, some w16, some w92, none, none,
  none, none, some w1320, some w22, some w4583, some w503, some w343, some w6516, none, none, none, none,
  none, some w1479, some w532, some w8539, none, some w29184, none, none, none, none, none, none,
  some w1502, some w23, none, none, none, none, none, none, none, none, none, some w1467,
  some w35, some w29181, none, none, none, none, none, none, none, none, some w1505, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w17519, none, some w25077,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group13_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 700507972930, 0, 0, 0, 0, 0, 0, 0,
  581519415715, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 700507956820, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700507972165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700507956310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700505735800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13494548625, 18632700465, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 13313205570, 18630611250, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22588918035, 27181680915,
  32369885715, 36276889875, 40926265875, 45507564579, 0, 0, 0, 0, 23211873060,
  27793174820, 32364504660, 36349554980, 41390601812, 43781748260, 0, 0, 0, 0,
  0, 27792585285, 31837065797, 36348965445, 0, 43781616197, 0, 0, 0,
  0, 0, 0, 32364504150, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36795729255, 41390589287, 43781608487, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2271810340, 0, 2736351012, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group13_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910417410583, group13_pathWords63, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group13_pathWords63.checked 17910417410583 = true from checked_of_cells (cells := group13_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch93 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group13_seed0, group13_seed1, group13_seed2, group13_seed3, group13_seed4, group13_seed5, group13_seed6, group13_seed7, group13_seed8, group13_seed9, group13_seed10, group13_seed11, group13_seed12, group13_seed13, group13_seed14, group13_seed15, group13_seed16, group13_seed17, group13_seed18, group13_seed19, group13_seed20, group13_seed21, group13_seed22, group13_seed23, group13_seed24, group13_seed25, group13_seed26, group13_seed27, group13_seed28, group13_seed29, group13_seed30, group13_seed31, group13_seed32, group13_seed33, group13_seed34, group13_seed35, group13_seed36, group13_seed37, group13_seed38, group13_seed39, group13_seed40, group13_seed41, group13_seed42, group13_seed43, group13_seed44, group13_seed45, group13_seed46, group13_seed47, group13_seed48, group13_seed49, group13_seed50, group13_seed51, group13_seed52, group13_seed53, group13_seed54, group13_seed55, group13_seed56, group13_seed57, group13_seed58, group13_seed59, group13_seed60, group13_seed61, group13_seed62, group13_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group14_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w990, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1464, some w4343, some w12994,
  some w79, some w141, none, none, some w17, some w121, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, some w134, some w319, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w156, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w187, none, none, none, none, none, none, none, none, some w1711, some w5591,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2739
]
private def group14_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581592896545, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792725025, 31837082657, 36349105185,
  40926265905, 45507564321, 0, 0, 15729124674, 18630611730, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45421438584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2838570616
]⟩

private def group14_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759522583, group14_pathWords0, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group14_pathWords0.checked 17911759522583 = true from checked_of_cells (cells := group14_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w4029, none, some w4435, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w2928, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4559, some w5517, some w2665, some w14, some w1233, some w7336, some w350,
  some w79, some w41, none, none, some w17, some w2878, some w15, none, some w254, some w360, none, some w6521,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w5527, some w22, some w5259, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w4584, some w23, none, some w1377, none, none, none, none, none, none, none, some w5019,
  some w35, some w4386, none, none, none, none, none, none, none, none, some w5279, some w6182,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w12551, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24393, none, some w11215, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group14_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581492626465, 0,
  701816722465, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727260935800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757554225, 14621955105, 18681914145, 23211909921, 27792851505, 31736812577, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18681914130, 23211909906, 0, 32373957954,
  36345324306, 0, 43863545154, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 24032719140,
  27793174820, 32368898340, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32368763190, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36863873895, 41390589287, 45453808487, 0,
  0, 0, 0, 0, 0, 0, 0, 40066168440, 45453817464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023056161,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2303992679, 0, 2840863591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group14_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443878935, group14_pathWords1, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group14_pathWords1.checked 17914443878935 = true from checked_of_cells (cells := group14_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1025, some w902, some w10219,
  some w80, some w41, none, none, some w17, some w121, some w15, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w156, some w22, some w622, some w2336, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, none, none, none, none, none, none, none, none,
  some w222, some w23, none, some w1377, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w1106, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w8414, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group14_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 31769375012, 36345295140, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 0, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1450742561, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271818020, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group14_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17915517616695, group14_pathWords2, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords2.checked 17915517616695 = true from checked_of_cells (cells := group14_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w1424, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, some w1313, some w7920,
  some w1483, some w8628, none, none, some w17, some w121, some w15, none, some w254, some w2757, none, some w1695,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w22, some w1541, some w12999, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1691, some w160, some w897, none, none, none, none, none, none,
  some w159, some w3666, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w187, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23734, some w2426, none, none, none, some w4760,
  none, none, none, none, none, some w9114, none, none, none, some w14833, none, none,
  none, none, none, none, none, none, none, some w17917
]
private def group14_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 582407836705, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 32366810145, 36896658465,
  40923190305, 45486593057, 0, 0, 15729124674, 18630611730, 23211909906, 0, 32373957954,
  36400489794, 0, 45507372354, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27793174820, 32373957924, 36400489764, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36899590725, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450783012, 1737044260, 0, 0, 0, 2843095332, 0, 0, 0,
  0, 0, 1737044261, 0, 0, 0, 2843095333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2842890838
]⟩

private def group14_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919812719255, group14_pathWords3, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group14_pathWords3.checked 17919812719255 = true from checked_of_cells (cells := group14_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w107, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w302, none, some w914,
  some w80, some w982, none, none, some w17, some w121, some w15, some w303, none, some w988, some w85, some w1015,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w156, some w1970, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w222, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w286,
  some w35, some w187, none, none, none, none, none, none, none, none, some w355, some w1771,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2425, none, some w250, none, some w8456, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group14_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591152960545, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27238441761, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630611730, 23211909906, 27238441746, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23211880740,
  27238412580, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32366470230, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 45417121144,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702400801, 0,
  2271560481, 0, 2843034401, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group14_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919813239351, group14_pathWords4, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords4.checked 17919813239351 = true from checked_of_cells (cells := group14_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w70, none, some w1046, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w1381, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w1597, some w1790, some w1444, some w9295,
  some w1483, some w1772, none, none, some w17, some w377, some w1616, some w1762, some w1465, some w9294, none, some w1748,
  none, none, none, some w134, some w280, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w1643, some w15190, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, some w2346, none, none, none, none, none, none, none, none, some w140, some w5868,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3262, none, some w1993, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6427
]
private def group14_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519909665, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700391380600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22708445985, 27189080865, 32367797025, 36394328865,
  40923190305, 45438366497, 0, 0, 15729124674, 18630681362, 22708445970, 27189080850, 32367797010,
  36394328850, 0, 45438366482, 0, 0, 0, 18630611475, 23211885075, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32365426260, 36391958100, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774461287, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2303025953, 0, 2839896865, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839679864
]⟩

private def group14_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17921423331863, group14_pathWords5, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords5.checked 17921423331863 = true from checked_of_cells (cells := group14_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w30287, some w845, some w422, none, some w228, some w50, none, none, none, some w25,
  some w30286, some w1527, some w10418, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w31657, some w10443, some w7026, none, none, none, none, none, some w31, some w2835, some w15650,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w13389, none, none, none, none,
  none, none, none, none, none, none, some w13429, none, none, none, none, none,
  none, none, none, none, none, some w13456, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, some w27391, some w1067,
  none, none, none, none, some w436, some w5797, some w15, some w5530, some w3836, some w607, some w124, some w88,
  none, none, none, some w12783, some w111, some w11314, some w27390, some w13033, some w123, some w93, none, none,
  none, none, some w563, some w82, some w3401, some w8554, some w4369, some w546, none, none, none, none,
  none, some w400, some w11387, some w28085, some w11485, some w2766, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w28050,
  some w13131, none, none, none, none, none, none, none, none, none, some w28686, some w13180,
  none, none, none, none, none, none, none, none, none, some w29095, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23635, some w1385, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12526, some w6851, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group14_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361172149090, 434890119730, 517983327250, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361172148835, 434890119715, 517982278675,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 591147725140, 654818550100, 728120893780, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591147725125, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147717655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662270460280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700722714505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 32373892417, 36946732353,
  0, 0, 0, 0, 15729124626, 18546727474, 23211909906, 27136662066, 32373957906,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18546727459, 23211909651, 27136662051,
  32373892371, 36945941523, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373957140, 36946732308, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373957141, 36946732821, 40926159381, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945941527, 41391903767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41379250552, 43795169656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592718217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1366858275,
  1737073171, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073173, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group14_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997965391, group14_pathWords6, 3, [2, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords6.checked 18038997965391 = true from checked_of_cells (cells := group14_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  none, some w97, none, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, some w1644, some w1586,
  some w80, some w7996, none, none, some w183, some w51, some w15, some w1763, none, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, none, some w2150, none, some w176, none, none,
  none, none, some w264, some w168, some w352, some w9309, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w159, some w174, some w1175, some w1003, none, none, none, none, none, none, none, some w200,
  some w167, none, none, none, none, none, none, none, none, none, some w234, some w161,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group14_pathWords7 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  0, 591146415700, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 32373949729, 36947060001,
  40926266145, 45507364129, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  0, 36946011459, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27793170740, 32373936724, 36945880884, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 40921805910, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group14_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998123175, group14_pathWords7, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group14_pathWords7.checked 18038998123175 = true from checked_of_cells (cells := group14_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w97, none, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1443, some w14, some w1688, none, some w1575,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1550, none, some w1199, some w85, some w142,
  none, none, none, some w158, some w111, none, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9311, some w1403, some w8638, none, none, none, none,
  none, some w752, some w169, some w9310, none, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w5765, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group14_pathWords8 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18583488289, 23211909921, 27173422881, 0, 36946929441,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36946011444, 40921806420, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946010949, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1403619105, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group14_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997996327, group14_pathWords8, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords8.checked 18038997996327 = true from checked_of_cells (cells := group14_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w24, some w5879, some w3, some w137, some w797, none, some w13390, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w5071, some w97, none, some w32980, none, none, none, none, none, some w66, some w1405, some w1176,
  none, some w8759, none, none, none, none, none, none, some w4852, none, none, some w13496,
  none, none, none, none, none, none, none, some w5342, none, none, none, none,
  none, none, none, none, none, none, some w5351, none, none, none, none, none,
  none, none, none, none, none, some w5364, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w14994, none, none,
  none, some w1275, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, some w168, none, none, none, some w8638, none, none, none, none,
  none, some w752, none, none, none, some w1100, none, none, none, none, none, none,
  none, none, none, some w7995, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  some w5765, some w149, none, none, none, some w25159, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, none, some w3817,
  none, none, none, none, none, some w5486, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w12738
]
private def group14_pathWords9 : PathTable 10 := ⟨#[
  0, 182946518065, 228815575585, 298089816865, 362514326305, 434926880545, 0, 591150737185, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943140, 591146415700, 0, 728116573540, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517981943110, 0, 0, 728116573510, 0, 0, 0,
  0, 0, 0, 0, 591129695335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982103160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696109000585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 26904987425, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 0, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 0, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 1403619105, 1737073441, 0,
  0, 0, 2740217633, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 1737073205, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205894
]⟩

private def group14_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998000423, group14_pathWords9, 2, [0, 3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords9.checked 18038998000423 = true from checked_of_cells (cells := group14_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, some w25,
  some w744, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, none, some w790, none, none, none, none, none, some w66, some w6555, some w1176,
  none, some w32981, none, none, none, none, none, none, some w74, none, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, some w340, some w14, none, none, none,
  none, some w1275, none, none, none, some w359, some w15, none, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w264, none, none, none, none, some w9410, none, none, none, none,
  none, none, none, none, none, some w1100, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5479, none, some w2524,
  some w1786, none, none, none, none, some w244, none, none, none, some w3257, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w3817,
  none, none, none, none, none, none, none, none, none, some w7301
]
private def group14_pathWords10 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 517981943365, 591146415685, 0, 728116573765, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 45507560225, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  0, 0, 0, 0, 45507294804, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634801, 0, 1135183649, 1450744353, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205893
]⟩

private def group14_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998004263, group14_pathWords10, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords10.checked 18038998004263 = true from checked_of_cells (cells := group14_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, none, some w84, none, some w9464, some w19756, some w4867, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, some w25,
  none, some w322, none, none, none, some w741, none, none, none, none, some w4189, some w490,
  some w72, some w7000, none, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, none, none, none, none, none, none, none, none, some w6999, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7842, some w209, none, some w2251, none, none,
  none, some w1335, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, none, some w1789, none, none, none, some w5300, none, none,
  none, none, none, some w12878, none, none, none, some w13262, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6969, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w2110,
  none, some w149, none, none, none, some w25160, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9099, none, some w1385, none, none,
  none, some w2115, none, none, none, none, none, some w23898, none, none, none, some w14736,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14735
]
private def group14_pathWords11 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 0, 434991899425, 0, 591150741025, 654786832945,
  728118944305, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 444690731860,
  517982987860, 591129695860, 0, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 591129695350, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14302091809, 18630613537, 0, 27186993697, 0, 0,
  0, 45507433249, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 0, 27186993699,
  0, 0, 0, 45507434019, 0, 0, 0, 0, 0,
  27793171284, 0, 0, 0, 45507552084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1200202529, 0, 1737073441, 0,
  0, 0, 2740221473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 0,
  1737073171, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 1737073492, 0, 0, 0, 2719176308, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2719175798
]⟩

private def group14_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998190855, group14_pathWords11, 2, [0, 2, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords11.checked 18038998190855 = true from checked_of_cells (cells := group14_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w883, some w1, some w3, some w915, some w84, some w59, some w19680, some w7484, some w208, none, none,
  none, some w2, none, some w83, none, some w13391, none, some w207, none, none, none, some w25,
  none, some w322, none, some w3716, none, some w0, none, none, none, none, some w7, none,
  some w265, some w311, some w7004, some w3204, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w3001, some w4421, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w3389, none, some w188,
  some w1646, some w41, none, none, some w17, some w51, some w203, some w692, some w254, none, some w1621, some w3692,
  none, none, none, some w158, some w1120, some w1789, some w2674, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w3844, some w4002, some w165, none, none, none, none,
  none, some w87, some w21, some w4164, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w28046, some w1200, some w1923, none, none, none, none, none, none, none, some w7924,
  some w4614, none, none, none, none, none, none, none, none, none, some w9348, some w6175,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w4751, some w2017, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, some w10035, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1867
]
private def group14_pathWords12 : PathTable 10 := ⟨#[
  0, 182946387505, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591131989105, 654786837025,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591151843090,
  0, 728118944530, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591132976915, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591147398740, 654733620820, 728115590740, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 654734664790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  0, 40924177170, 45507434034, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373884259, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36946997540, 40920823380, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946712389, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36945817910, 40920884310, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2269471521, 2587251745, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 2557747510, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911864
]⟩

private def group14_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998225431, group14_pathWords12, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords12.checked 18038998225431 = true from checked_of_cells (cells := group14_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w24, some w740, some w3, some w823, some w84, some w431, some w11721, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w322, none, some w31626, none, some w741, none, none, none, none, some w77, none,
  some w72, some w311, some w13405, some w2706, none, none, none, none, none, some w66, none, some w11716,
  none, some w154, none, none, none, none, none, none, some w74, some w3001, some w3567, some w2406,
  none, none, none, none, none, none, none, some w9463, none, none, none, none,
  none, none, none, none, none, none, some w13430, none, none, none, none, none,
  none, none, none, none, none, some w13460, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w202, some w2251, none, some w1286,
  some w80, some w4831, none, none, some w3142, some w51, some w203, some w692, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, some w2290, none, some w2895, some w5300, none, none,
  none, none, some w264, some w168, some w582, some w11443, some w3409, some w1196, none, none, none, none,
  none, some w308, some w169, some w4164, some w1182, some w3691, none, none, none, none, none, none,
  some w336, some w28099, some w3164, some w8640, none, none, none, none, none, none, none, some w2502,
  some w10294, none, none, none, none, none, none, none, none, none, some w2546, some w13186,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, some w5501, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w24713, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4318
]
private def group14_pathWords13 : PathTable 10 := ⟨#[
  0, 182946518065, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 591147717745, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591135065875, 0, 728118944275, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591147398740, 654734665300, 728115652180, 0, 0, 0, 0, 0,
  444690731845, 0, 591135183685, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 591147398230, 654733620310, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591149752855, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662303023480, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701243725705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 22675039009, 27186993697, 0, 36946859553,
  40926266145, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  32373892419, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36945948980, 40920884820, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712389, 40926057285, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36946866470, 40920822870, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41393938967, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43827732856,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 2587121185, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2557751590, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867384
]⟩

private def group14_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998223399, group14_pathWords13, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords13.checked 18038998223399 = true from checked_of_cells (cells := group14_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w4835, none, some w11660, none, some w15646, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w7000, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w6999, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w9198, some w7842, some w209, some w14950, some w2251, none, some w28053,
  some w80, some w1335, none, none, some w183, some w11263, none, some w26663, none, none, some w85, some w1348,
  none, none, none, some w158, some w1120, some w1789, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w9311, some w10284, some w8638, none, none, none, none,
  none, some w752, some w169, some w3282, some w2299, some w1100, none, none, none, none, none, none,
  some w862, some w28052, some w1175, some w1195, none, none, none, none, none, none, none, some w7923,
  some w167, none, none, none, none, none, none, none, none, none, some w9347, some w161,
  none, none, none, none, none, none, none, none, none, some w10308, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14509, some w1841, none, some w6856, none, none,
  none, none, none, none, none, some w5486, none, some w24439, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group14_pathWords14 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289213553185, 0, 434672015905, 0, 591136183345, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129695860, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129695350, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434149169, 14302091809, 18630613537, 22355155489, 27186993697, 0, 36946003249,
  40926266145, 45507433249, 0, 0, 14049315234, 18075847074, 0, 27167000994, 0,
  0, 40926266130, 45507433234, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36946011444, 41373881972, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945741669, 41373878117, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36946002774, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605959, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506812809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1395300468, 1737073204, 0, 2309100372, 0, 0, 0, 0, 0,
  0, 0, 1737073205, 0, 2309125173, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group14_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120347431, group14_pathWords14, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords14.checked 17764120347431 = true from checked_of_cells (cells := group14_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w24, some w3177, some w3, some w5317, some w84, none, some w6565, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w97, none, some w790, none, none, none, none, none, some w66, none, some w1059,
  none, none, none, none, none, none, none, none, some w74, some w905, none, some w758,
  none, none, none, none, none, none, none, some w798, none, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w202, some w26624, none, some w526,
  some w80, some w449, none, none, some w8470, some w51, some w203, some w692, none, some w9323, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, some w2150, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w1403, some w9410, none, none, none, none,
  none, some w308, some w169, some w9310, some w7948, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w7924,
  some w7400, none, none, none, none, none, none, none, none, none, some w9348, some w7962,
  none, none, none, none, none, none, none, none, none, some w9371, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9981, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w17570
]
private def group14_pathWords15 : PathTable 10 := ⟨#[
  0, 182946518065, 233345423905, 298089816865, 370247506465, 434991899425, 0, 591151843105, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 591129700165, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 22675039009, 26650122785, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14584088994, 18630613554, 22675038994, 27186993714, 0,
  36946990194, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 41373886277, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945749319, 41373885767, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376175224, 43506881656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43543512969, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450457633, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309125174
]⟩

private def group14_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998258215, group14_pathWords15, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords15.checked 18038998258215 = true from checked_of_cells (cells := group14_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1362, some w84, none, some w721, some w110, some w13, none, none,
  none, some w2, some w1361, some w83, none, none, none, some w12, none, none, none, some w25,
  some w6536, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w97, none, none, none, none, none, none, none, some w66, some w1405, some w1176,
  none, some w8759, none, none, none, none, none, none, some w74, some w905, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2071, none, none, some w202, some w2387, none, none,
  none, some w1275, none, none, none, none, some w203, some w2386, none, none, none, some w1349,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w308, none, none, none, some w1100, none, none, none, none, none, none,
  none, none, none, some w7995, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6834, none, none,
  some w9981, some w149, none, none, none, some w1944, none, none, none, none, some w2380, some w312,
  none, none, none, some w4557, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, none, some w7301, none, none,
  none, none, none, none, none, none, none, some w12738
]
private def group14_pathWords16 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 370567389985, 434991899425, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 370567389715, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591146415685, 0, 728116573285, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157105, 0, 0, 22675039009, 26970006305, 0, 0,
  0, 45507560225, 0, 0, 0, 0, 22675038994, 26970006290, 0,
  0, 0, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 0, 0, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507285830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714634289, 0, 0, 1450457633, 1737073441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 1417189938, 1737073426,
  0, 0, 0, 2844214034, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 0, 2844205893, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205894
]⟩

private def group14_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998262311, group14_pathWords16, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords16.checked 18038998262311 = true from checked_of_cells (cells := group14_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w97, none, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, none, some w5559,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w2150, none, none, none, none,
  none, none, some w1599, some w168, some w1322, some w9311, some w343, some w8638, none, none, none, none,
  none, some w752, some w169, some w284, none, some w1100, none, none, none, none, none, none,
  some w862, some w174, some w1175, some w1195, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w24440, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group14_pathWords17 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 0, 36946859809,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373871444, 36946011444, 41390601812, 45507285844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 40921805910, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309125428, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group14_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998516519, group14_pathWords17, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords17.checked 18038998516519 = true from checked_of_cells (cells := group14_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w10377, some w704, some w8670, none, some w15646, none, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  some w265, some w7469, none, some w790, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w3821, some w1282, some w9228, none, some w28055,
  some w80, some w973, none, none, some w183, some w14906, some w4329, some w11310, none, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w2150, none, none, none, none,
  none, none, some w1599, some w168, some w1374, some w28057, some w1403, some w9410, none, none, none, none,
  none, some w308, some w169, some w9310, none, some w1100, none, none, none, none, none, none,
  some w336, some w28056, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4305,
  none, some w9110, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1841, none, some w14663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group14_pathWords18 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 289465211425, 361691126305, 426367293985, 0, 591136183345, 0,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  517981943380, 591129700180, 0, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18093742625, 23211909681, 27238441521, 0, 36946007089,
  40926266145, 45507494689, 0, 0, 14049315234, 18091575714, 22605695394, 26647955874, 0,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 32373880404, 36946007604, 40921806420, 45507294804, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946010949, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36946007094, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531681, 0, 1702402593, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073204, 0, 2309125684, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group14_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764120613415, group14_pathWords18, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords18.checked 17764120613415 = true from checked_of_cells (cells := group14_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w84, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w97, none, none, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w905, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w202, some w302, none, some w5559,
  some w80, some w973, none, none, some w183, some w273, some w203, some w303, none, some w1199, some w85, some w993,
  none, none, none, some w1052, some w1120, some w1121, none, some w2150, none, none, none, none,
  none, none, some w1599, some w168, none, some w407, some w343, none, none, none, none, none,
  none, some w308, some w169, some w1692, some w2299, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7257, some w1841, none, some w11132, none, none,
  none, none, none, none, none, some w1614, none, some w2111, none, none, none, none,
  none, none, none, none, none, some w5776
]
private def group14_pathWords19 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434991899425, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591146415190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 22675039009, 27238441761, 0, 36946859809,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 22675038994, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 22675038739, 27238441491,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650949, 41373878117, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637748, 1737073204, 0, 2309125716, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 2309100357, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267100246
]⟩

private def group14_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998778407, group14_pathWords19, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords19.checked 18038998778407 = true from checked_of_cells (cells := group14_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, some w730, some w845, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w1589, some w1527, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w401, some w311, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, none,
  none, none, none, none, some w436, some w7846, some w15, some w1618, some w8505, some w913, some w124, some w88,
  none, none, none, some w10118, some w111, some w2287, some w12905, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w1109, some w928, some w1009, none, none, none, none,
  none, some w400, some w86, some w958, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, none, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2202, none, some w17294, some w312,
  none, none, none, none, none, none, none, none, some w17293, some w1385, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12526
]
private def group14_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049300, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124626, 18624322098, 23211909906, 27180702258, 31760882226,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18624322083, 23211909651, 27180702243,
  31760882211, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36946712148, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36946712421, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070226, 0, 1410898482, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 1410898467,
  1737073171, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073173
]⟩

private def group14_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000057423, group14_pathWords20, 3, [1, 2, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group14_pathWords20.checked 18039000057423 = true from checked_of_cells (cells := group14_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w137, none, none, none, none, none, none, none,
  some w26, some w2, some w136, some w845, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w744, some w1527, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w344,
  some w5072, some w311, some w598, none, none, none, none, none, none, some w31, some w833, some w3310,
  some w5910, none, none, none, none, none, none, none, some w4200, none, none, none,
  none, none, none, none, none, none, none, some w4648, none, none, none, none,
  none, none, none, none, none, none, some w4653, none, none, none, none, none,
  none, none, none, none, none, some w4657, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w14, none, none, none,
  none, none, none, none, some w1478, some w359, some w15, some w1618, some w10167, some w913, some w124, some w88,
  none, none, none, some w1463, some w111, some w2287, some w10166, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w895, some w2296, some w928, some w1009, none, none, none, none,
  none, some w400, some w86, some w13028, some w6501, some w6173, none, none, none, none, none, none,
  some w1420, some w9314, none, none, none, none, none, none, none, none, none, some w1645,
  some w8583, none, none, none, none, none, none, none, none, none, some w1768, some w9380,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12483, some w1385, some w5771, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12526, some w6851, none, none, none, none, none,
  none, none, none, none, some w24139
]
private def group14_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 362514326305, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434890119730, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 362514326035, 434890119715, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983049060, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147398725, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983049030, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147390055, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265218680, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700638848905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 23211909906, 27180702258, 31744105010,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 23211909651, 27180702243,
  31744104995, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373940564, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 36945622597, 41391584837, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711878, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391576167, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789928056,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1416069411,
  1737073171, 1985221283, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073173, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023366982
]⟩

private def group14_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000064591, group14_pathWords21, 3, [2, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group14_pathWords21.checked 18039000064591 = true from checked_of_cells (cells := group14_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w477, some w1111, some w473, some w228, some w50, none, none, none, some w25,
  none, some w4635, some w1556, some w2560, some w227, some w56, none, none, none, none, some w27, some w11661,
  some w11686, some w426, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w11712, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w10447, none, none, none, none, none,
  none, none, none, none, none, some w10461, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w5248, some w5549, some w1902,
  some w2504, some w141, none, none, none, some w51, some w15, some w1618, some w851, some w913, some w1091, some w142,
  none, none, none, some w158, some w111, some w2287, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w11288, some w82, some w11356, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w862, some w90, some w18930, some w1434, none, none, none, none, none, none, none, some w11439,
  some w13087, some w11608, none, none, none, none, none, none, none, none, some w13140, some w10312,
  none, none, none, none, none, none, none, none, none, some w13189, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w1295,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6406
]
private def group14_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508217039410, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 508217039395,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434723463700,
  508201441300, 591129704020, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591129760630, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662019920920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696714084745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27170216481, 32373880129, 36947060033,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373953554,
  36344959906, 41397146642, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 22406603284,
  27793175060, 31763109908, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 41374217046, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36945610039, 40821732711, 45501003111, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146648, 43544630296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2271559971, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309100374
]⟩

private def group14_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000154895, group14_pathWords22, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords22.checked 18039000154895 = true from checked_of_cells (cells := group14_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w529, none, some w2402, none, none, none, none,
  some w26, some w2, none, some w600, some w1111, some w473, some w228, some w50, none, none, none, some w25,
  none, some w8021, some w1556, some w2560, some w227, some w56, none, none, none, none, some w27, some w13318,
  some w15576, some w2459, some w8721, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w13383, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w10447, none, none, none, none, none,
  none, none, none, none, none, some w10461, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w209, some w14, some w6109, some w1572, some w1586,
  some w8577, some w1037, none, none, none, some w51, some w15, some w1618, some w1270, some w913, some w1091, some w88,
  none, none, none, some w158, some w111, some w2287, some w8518, some w881, some w18940, some w176, none, none,
  none, none, some w563, some w82, some w18429, some w9290, some w5035, some w920, none, none, none, none,
  none, some w146, some w86, some w1218, some w3676, some w739, none, none, none, none, none, none,
  some w159, some w90, some w15342, some w1003, none, none, none, none, none, none, none, some w13032,
  some w18846, some w19275, none, none, none, none, none, none, none, none, some w15341, some w10312,
  none, none, none, none, none, none, none, none, none, some w15402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w17568,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group14_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690801985, 0, 591132058945, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508217039410, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690748435, 508217039395,
  591129761395, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 434506330900,
  508185712660, 591152960020, 654820156180, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591133938550, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662019920920, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696714084745,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613537, 23211909921, 27156645681, 32373941569, 36947060001,
  40926259761, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180702258, 32373937234,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18630613539, 23211909651, 27180702243,
  32373888019, 36344959651, 41378281491, 45507564051, 0, 0, 0, 0, 23211909652,
  27793175060, 31762061332, 36344865556, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36945606501, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41397260886, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36945871159, 40823499319, 45501141559, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146136, 43544630296,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879047561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2309116947, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group14_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000154767, group14_pathWords23, 3, [2, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords23.checked 18039000154767 = true from checked_of_cells (cells := group14_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, some w730, some w30548, some w1111, some w473, some w228, some w50, none, none, none, some w25,
  some w1589, some w30547, some w1556, some w11717, some w227, some w56, none, none, none, none, some w27, none,
  some w401, some w10436, some w8719, some w3741, none, none, none, none, none, some w31, none, some w3436,
  none, none, none, none, none, none, none, none, some w34, some w2698, some w2461, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w19803, none, none, none, none, none,
  none, none, none, none, none, some w19875, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w209, some w14, none, none, some w18724,
  some w1299, none, none, none, none, some w7846, some w15, some w1618, some w9252, some w913, some w1091, some w88,
  none, none, none, some w10118, some w111, some w2287, some w4781, some w881, some w13124, some w93, none, none,
  none, none, some w563, some w82, some w2890, some w5276, some w6491, some w7433, none, none, none, none,
  none, some w675, some w86, some w4166, some w3676, some w739, none, none, none, none, none, none,
  some w725, some w90, some w761, some w943, none, none, none, none, none, none, none, some w781,
  some w113, none, none, none, none, none, none, none, none, none, some w28691, some w19100,
  none, none, none, none, none, none, none, none, none, some w29103, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1385, none, some w24441,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24463, some w10034, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24814
]
private def group14_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434891236210, 508217039410, 591152960530,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434891235955, 508217039395,
  591136183315, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591152682580, 654775031380, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591147786565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 654775030870, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662271579160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700740616585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18630613537, 23211909921, 0, 0, 36946011457,
  41391973697, 0, 0, 0, 0, 18624322098, 23211909906, 27180702258, 31763564962,
  36344959906, 41397146642, 45507564562, 0, 0, 0, 18624322083, 23211909651, 27180702243,
  31763564963, 36344959651, 41380369427, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373872212, 36946736660, 40922912340, 45507286612, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36947042629, 40923439429, 45507354949, 0, 0, 0,
  0, 0, 0, 32373871702, 36946711638, 40922911830, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36945610087, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369432, 43796288536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620297, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171, 0, 2309125651, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309190166, 2557714966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586998296
]⟩

private def group14_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000221199, group14_pathWords24, 3, [2, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group14_pathWords24.checked 18039000221199 = true from checked_of_cells (cells := group14_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, some w1362, some w84, none, none, none, none, none, none,
  some w26, some w2, some w1361, some w83, some w1111, none, some w228, some w50, none, none, none, some w25,
  some w6536, some w322, some w1556, none, some w227, some w56, none, none, none, none, some w27, none,
  none, none, some w598, none, none, none, none, none, none, some w31, some w833, some w694,
  some w5910, none, none, none, none, none, none, none, some w34, none, some w8729, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w340, some w202, some w2387, none, none,
  none, none, none, none, some w1478, some w359, some w203, some w2386, some w10167, some w913, some w124, some w88,
  none, none, none, some w1463, some w1120, some w11313, some w10166, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, none, none, some w2449, some w1009, none, none, none, none,
  none, some w675, some w86, some w2339, some w8580, some w6173, none, none, none, none, none, none,
  some w1420, some w90, some w18959, some w11572, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4532, none, none, some w312,
  none, none, none, none, none, none, none, none, none, some w1385
]
private def group14_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 370567389715, 434991899155, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 662265427525, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265427030, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18916942625, 22675039009, 26970006305, 0, 0,
  0, 0, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 31744105010,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18916942355, 22675038739, 26970006035,
  31744104995, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793170757, 32373940549, 36946711653, 41374217797, 43790136901, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 41391589190, 43790136406, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069714, 0, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1737073171
]⟩

private def group14_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000293903, group14_pathWords25, 3, [1, 2, 5]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group14_pathWords25.checked 18039000293903 = true from checked_of_cells (cells := group14_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, some w10398, some w1111, none, some w228, some w50, none, none, none, some w25,
  none, some w11671, some w1556, none, some w227, some w56, none, none, none, none, some w27, some w782,
  none, none, some w598, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w430, some w130, some w274, some w14, some w302, none, none,
  none, none, none, none, some w1477, some w273, some w15, some w303, some w11346, some w913, some w124, some w88,
  none, none, none, some w1052, some w111, some w1121, some w12897, some w881, some w123, some w93, none, none,
  none, none, some w1582, some w82, some w895, none, some w2449, some w1009, none, none, none, none,
  none, some w400, some w86, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w90, some w10293, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w9091, some w6837, none, none,
  none, none, some w398, none, none, none, none, some w3950, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w17689
]
private def group14_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443792529970, 508217039410, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 443792529955, 508217039395,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157377, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31475669554,
  36344959906, 40926265650, 45507564562, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31475669539, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 32373940564, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 41391589206, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983069970, 1164411186, 0, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 1164411171, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2585888596
]⟩

private def group14_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000547919, group14_pathWords26, 3, [1, 2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group14_pathWords26.checked 18039000547919 = true from checked_of_cells (cells := group14_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w634, none, some w3722, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w354, some w50, none, none, none, some w25,
  some w609, none, some w10418, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w72, none, some w215, none, none, none, none, none, none, some w31, some w19535, none,
  some w3091, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w18056, some w1318, some w14, none, some w18467, some w1067,
  some w18855, some w5875, none, none, none, some w51, some w15, some w6901, none, some w1273, some w124, some w771,
  none, none, none, some w158, some w111, some w4773, none, some w13033, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w18418, some w266, some w4818, some w1451, none, none, none, none,
  none, some w4775, some w86, some w15173, some w1288, some w5042, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w18941, some w114,
  none, none, none, none, none, none, none, none, none, some w19060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24089, none, some w4545, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group14_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517983069505, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361086028195, 0, 517982278675,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 507520758085, 0, 662372229445, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15194023233, 18630588961, 23211909921, 0, 32273229121, 36946732353,
  40863163713, 45503112513, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36946658658, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36945941523, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 31720047380, 36946650708, 41398264340, 45507552020, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36342214981, 40926064965, 43896938821, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41379250488, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592717193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2017075525, 0, 2557878597, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group14_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006317071, group14_pathWords27, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords27.checked 18039006317071 = true from checked_of_cells (cells := group14_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, some w2691, none, some w3722, none, none, none,
  some w26, some w2, some w4016, none, some w422, none, some w354, some w50, none, none, none, some w25,
  some w3077, none, some w2614, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w265, none, some w215, none, none, none, none, none, none, some w31, some w19536, none,
  some w2700, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w18021, some w130, some w1318, some w14, none, some w1503, some w4162,
  some w2344, some w5575, none, none, none, some w51, some w15, some w6901, none, some w607, some w124, some w3072,
  none, none, none, some w158, some w111, some w4773, none, some w3994, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w18420, some w1143, some w4369, some w546, none, none, none, none,
  none, some w4775, some w86, some w4354, some w564, some w1274, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w18924, some w114,
  none, none, none, none, none, none, none, none, none, some w19037, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8401, none, some w11147, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4548
]
private def group14_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 517982086465, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361102805410, 0, 517983327250, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361090352995, 0, 517981947235,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517981943380, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 507755766085, 0, 654818550085, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433895233, 15729124673, 18630588961, 23211909921, 0, 32373957953, 36945749313,
  41398265153, 43545748801, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36946990098, 40926265650, 45503370258, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36945610083, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 31734735380, 36945606228, 40926159380, 45507555860, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36343259461, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507868553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1983521093, 0, 2553946437, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585871719
]⟩

private def group14_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006319119, group14_pathWords28, 3, [4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group14_pathWords28.checked 18039006319119 = true from checked_of_cells (cells := group14_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w797, some w59, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w448, none, some w188,
  some w80, some w3073, none, none, some w17, some w51, some w15, some w1550, some w254, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, some w277, some w2674, some w2150, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w5848, some w37,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w7276, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group14_pathWords29 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434926880545, 517983327265, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27793175585, 0, 36946990113,
  40926266145, 45507556385, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373957954,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181681059,
  32373884259, 36946011459, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557883425, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722456457
]⟩

private def group14_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006384695, group14_pathWords29, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group14_pathWords29.checked 18039006384695 = true from checked_of_cells (cells := group14_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w797, none, some w721, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  some w265, some w31627, some w7004, some w790, none, none, none, none, none, some w66, none, some w10432,
  none, none, none, none, none, none, none, none, some w74, some w19681, some w3567, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3821, some w14, some w7320, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1550, none, some w1199, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w2150, some w4812, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w1403, some w10365, none, none, none, none,
  none, some w308, some w169, some w18723, some w11501, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24438, some w11161, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4319
]
private def group14_pathWords30 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434926880545, 0, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591135848020, 654733620820, 728116573780, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591135847510, 654733620310, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18093742625, 23211909921, 27182930033, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182930034, 0,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36946011459, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40921806420, 45507229268, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945990469, 41374147397, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309124404, 2585884212, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585867896
]⟩

private def group14_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038998028839, group14_pathWords30, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group14_pathWords30.checked 18038998028839 = true from checked_of_cells (cells := group14_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w11635, some w9420, some w994, some w853, some w13382, some w13420, some w13, none, none,
  none, none, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w77, none,
  none, some w426, some w215, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, some w91,
  none, none, none, none, none, none, none, some w81, none, some w53, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14973, some w1761, none, some w15222,
  some w80, some w41, none, none, some w183, some w18092, none, some w1725, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, some w2290, some w2149, some w16, some w92, none, none,
  none, none, some w26465, some w168, some w27078, some w1522, some w1239, some w1196, none, none, none, none,
  none, some w26809, some w169, some w7375, some w1182, some w189, none, none, none, none, none, none,
  some w27077, some w174, some w181, some w192, none, none, none, none, none, none, none, some w5835,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w161,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14746
]
private def group14_pathWords31 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298084506145, 371390555185, 434923674145, 508219136545, 591132976945, 662034610225,
  728121033505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 661982312020, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23206599201, 27182799393, 0, 36945941553,
  40926266145, 45507564577, 0, 0, 14049315234, 18630281634, 0, 27182729634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373892419, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23206599204,
  27793170740, 31014397524, 36945753684, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27708203589, 32373871429, 36945949509, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 31014397014, 36945605718, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2724545417
]⟩

private def group14_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764128541239, group14_pathWords31, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords31.checked 17764128541239 = true from checked_of_cells (cells := group14_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w853, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w265, some w426, some w215, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w1318, some w14, some w1761, some w10169, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1725, some w1871, none, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, some w1143, some w1226, some w1130, none, none, none, none,
  none, some w752, some w169, some w1218, some w1160, none, none, none, none, none, none, none,
  some w862, some w174, none, none, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14518, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1841, none, none, none, none,
  none, none, none, none, none, some w5486
]
private def group14_pathWords32 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 508219136545, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  517981943380, 591129704020, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630588961, 23211909921, 27182799393, 31762979361, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 31763696034,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945606228, 41373890132, 43507021396, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450719777, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073204, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073205
]⟩

private def group14_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006450471, group14_pathWords32, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords32.checked 18039006450471 = true from checked_of_cells (cells := group14_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w426, some w215, some w705, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w7925,
  some w170, some w619, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group14_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591129704020, 661982312020, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722456457
]⟩

private def group14_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006452247, group14_pathWords33, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords33.checked 18039006452247 = true from checked_of_cells (cells := group14_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w853, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, none, none, none, none, none, some w77, none,
  some w265, some w15643, some w15681, some w3204, none, none, none, none, none, some w66, none, some w10432,
  none, none, none, none, none, none, none, none, some w74, some w11713, some w8725, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w1761, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w1725, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w4002, some w10365, none, none, none, none,
  none, some w308, some w169, some w11440, some w11501, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w5781, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14660, some w11161, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17687
]
private def group14_pathWords34 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 508219136545, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129949780, 661986489940, 728115590740, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129949270, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27182799393, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40920823380, 45507229268, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945621829, 41374147397, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557884961, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2309101364, 2585884212, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585884216
]⟩

private def group14_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006482983, group14_pathWords34, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords34.checked 18039006482983 = true from checked_of_cells (cells := group14_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w97, some w215, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w14, some w2747, none, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w6944, some w37,
  none, none, none, none, none, none, none, none, none, some w6955, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8439
]
private def group14_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591146415700, 661982312020, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 23211909921, 27181881393, 0, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41377163064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559318409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722456457
]⟩

private def group14_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006515735, group14_pathWords35, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords35.checked 18039006515735 = true from checked_of_cells (cells := group14_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w3556, some w84, some w853, some w2697, some w110, some w13, none, none,
  none, some w2, none, some w83, none, some w1880, none, some w12, none, none, none, some w25,
  none, some w322, none, some w2512, none, none, none, none, none, none, some w77, none,
  none, some w311, some w8057, some w2622, none, none, none, none, none, some w66, none, some w967,
  none, none, none, none, none, none, none, none, some w74, some w3001, some w8725, some w2406,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w9482, none, none, none, none, none,
  none, none, none, none, none, some w9493, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w10141, none, some w526,
  some w80, some w449, none, none, some w183, some w51, some w203, some w692, some w1871, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, some w4812, none, none, none,
  none, none, some w264, some w168, none, some w7899, some w3999, some w5873, none, none, none, none,
  none, some w308, some w169, some w4164, some w11503, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w3176, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w9369,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1703, none, some w250, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w6402, some w1670, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24762
]
private def group14_pathWords36 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317053985, 434991899425, 508219136545, 591131858545, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  591129961795, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591147398740, 653810300500, 728049481300, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591147398230, 661986489430, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661986366520, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696177214345,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27186969121, 0, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 27186993714, 31763696034,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 41374147907, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 35335009876, 40854713940, 45503051348, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712389, 41374155589, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45507228758, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43511075896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699185441, 0,
  2271560481, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266117206, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2585883704
]⟩

private def group14_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006609959, group14_pathWords36, 3, [0, 5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords36.checked 18039006609959 = true from checked_of_cells (cells := group14_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w215, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w414, some w274, some w14, some w302, some w281, some w1375,
  some w2343, some w141, none, none, some w17, some w273, some w15, some w303, none, none, some w267, some w142,
  none, none, none, some w1052, some w111, some w1121, some w2671, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w9251, none, some w162, some w1626, none, none, none, none,
  none, some w752, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w862, some w23, some w7950, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w23976, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7787, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group14_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 661982312020, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36344965681,
  41398260769, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  31763638659, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31762979364, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946650198, 41373894486, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1966643745,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023367510, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group14_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006839575, group14_pathWords37, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords37.checked 18039006839575 = true from checked_of_cells (cells := group14_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w797, some w853, some w721, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w97, some w215, some w814, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w758,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w10163, some w5559,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w1871, some w1199, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, some w2150, none, none, none, none,
  none, none, some w1599, some w168, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w308, some w169, some w284, some w1160, some w1100, none, none, none, none, none, none,
  some w336, some w174, some w1175, some w1875, none, none, none, none, none, none, none, some w1521,
  some w167, none, none, none, none, none, none, none, none, none, some w5848, some w161,
  none, none, none, none, none, none, none, none, none, some w6167, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, some w250, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9130, some w8425, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24778
]
private def group14_pathWords38 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434926880545, 508219136545, 591149754145, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591146415700, 661982312020, 728048498260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 31477766689, 36946859809,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 31763696034,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 36946011459, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946650981, 41373894501, 45507285829, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40921805910, 45507294294, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41380369464, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43610620809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  2271560481, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2199025236, 2553443924, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586268728
]⟩

private def group14_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006904871, group14_pathWords38, 3, [0, 3, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords38.checked 18039006904871 = true from checked_of_cells (cells := group14_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, some w730, some w845, some w5068, none, some w354, some w50, none, none, none, some w25,
  some w1589, some w1527, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w19788, some w2622, none, none, none, none, none, some w31, none, none,
  some w9483, none, none, none, none, none, none, none, some w34, none, some w13419, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w1540, some w15, some w14997, none, some w913, some w124, some w771,
  none, none, none, some w5518, some w111, some w4773, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, some w9262, some w1109, some w9349, some w8632, none, none, none, none,
  none, some w4775, some w86, some w958, some w7960, some w9372, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2736, some w1385, none, none,
  some w611, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261, none, none, some w11147, none, none, none,
  none, none, none, none, none, none, some w24773
]
private def group14_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 361154255395, 434890119715, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 662021019220, 728049481300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662021038405, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662021018710, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 17556871730, 23211909906, 27180630946, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 17556871715, 23211909651, 27180312963,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 32273208916, 36946712148, 41376314900, 45503092308, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 36946712421, 41398264133, 43545747781, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450744355,
  1737073171, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 0, 2553946437, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586019606
]⟩

private def group14_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006348815, group14_pathWords39, 3, [2, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group14_pathWords39.checked 18039006348815 = true from checked_of_cells (cells := group14_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w3182, some w627, some w2697, some w485, some w13, none, none,
  none, some w2, none, some w1982, none, some w1880, none, some w12, none, none, none, some w25,
  none, none, none, some w2512, none, some w19954, none, none, none, none, some w77, none,
  some w265, some w311, some w32042, some w3204, none, none, none, none, none, some w66, none, some w10432,
  none, some w32900, none, none, none, none, none, none, some w74, none, some w15684, some w2406,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w7495, none, none, none, none, none,
  none, none, none, none, none, some w7500, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w2668, none, some w526,
  some w80, some w2764, none, none, some w183, some w51, some w15, none, some w1619, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w18849, none, none, none,
  none, none, some w264, some w168, some w1374, some w10231, some w4002, some w29918, none, none, none, none,
  none, some w308, some w169, some w958, some w18942, some w3691, none, none, none, none, none, none,
  some w336, some w174, some w3164, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w7979,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w7809, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24780, some w9189,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group14_pathWords40 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434918561905, 508219267105, 591131858545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434926880530, 0, 591149754130,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  591129961795, 0, 728032044355, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591147398740, 662103471700, 728115590740, 0, 0, 0, 0, 0,
  444690731845, 0, 591129961285, 0, 728032043845, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 662103471190, 728115590230, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662303043880, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701244052105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27182929953, 0, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 0, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 40837276995, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945622580, 40920823380, 45502002740, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36946712421, 41381466949, 45507224389, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40920822870, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43827753256,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2587260961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586341684, 2844201524, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group14_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002157607, group14_pathWords40, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group14_pathWords40.checked 18039002157607 = true from checked_of_cells (cells := group14_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w24, some w1, some w3, some w78, some w994, some w627, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, some w448, none, some w526,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1725, some w1619, some w246, some w85, some w204,
  none, none, none, some w158, some w111, some w2537, some w248, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1522, some w1921, some w2399, none, none, none, none,
  none, some w87, some w21, some w1218, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w2028, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9144, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group14_pathWords41 : PathTable 10 := ⟨#[
  0, 182946518065, 251665994785, 298089816865, 371390559265, 434923674145, 508219267105, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 27793175585, 0, 36344969761,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182729634, 31763704194,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  31763630499, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36945753684, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2552460884, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group14_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002251831, group14_pathWords41, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group14_pathWords41.checked 18039002251831 = true from checked_of_cells (cells := group14_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w994, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w5236, some w14, some w2668, some w4341, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w1725, some w1619, none, some w85, some w142,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1322, some w1522, some w10288, some w2399, none, none, none, none,
  none, some w752, some w169, some w1218, some w282, some w9403, none, none, none, none, none, none,
  some w862, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w1053,
  some w2213, some w1389, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w3963, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24781, some w12646,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7283
]
private def group14_pathWords42 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 434923674145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18580281889, 23211909921, 27182929953, 31763109921, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 31763704194,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 36945753684, 41381487924, 45502133844, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 36945606501, 41390606181, 45501986661, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40837006695, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2740353057, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342228, 2726782260, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721408905
]⟩

private def group14_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002252071, group14_pathWords42, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group14_pathWords42.checked 18039002252071 = true from checked_of_cells (cells := group14_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, some w994, some w431, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w72, some w426, some w62, some w705, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w2668, none, some w1286,
  some w80, some w2764, none, none, some w183, some w51, some w15, some w1725, some w1387, none, some w85, some w204,
  none, none, none, some w158, some w111, none, some w2290, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w308, some w169, some w7375, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w5835,
  some w2213, some w11612, none, none, none, none, none, none, none, none, some w6496, some w161,
  none, none, none, none, none, none, none, none, none, some w6166, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2140,
  none, none, none, none, some w5501, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group14_pathWords43 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 434923674145, 517983196705, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 591129704020, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27182929953, 0, 36946859553,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 32373949794,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  32373892419, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945949509, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945941559, 40837006695, 45502321719, 0,
  0, 0, 0, 0, 0, 0, 0, 41379251064, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43592726409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164392993, 0, 0, 0,
  0, 2587121185, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group14_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002253863, group14_pathWords43, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group14_pathWords43.checked 18039002253863 = true from checked_of_cells (cells := group14_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w1981, some w59, some w107, some w614, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w265, some w426, some w62, some w1191, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w158, some w111, some w2537, some w2674, some w2149, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1374, some w1143, some w15320, some w165, none, none, none, none,
  none, some w87, some w21, some w1218, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w7925,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group14_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 434910103345, 517983327265, 591152960545, 654820256305,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517981943380, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630613539, 23211909651, 27181881459,
  32373884259, 36945811059, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373880404, 36945606228, 41381475924, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36945606501, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36945810999, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 2587251745, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group14_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002255895, group14_pathWords44, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords44.checked 18039002255895 = true from checked_of_cells (cells := group14_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w994, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, none,
  some w265, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w2668, none, some w526,
  some w80, some w2764, none, none, some w183, some w51, some w15, some w1725, some w1619, none, some w85, some w204,
  none, none, none, some w158, some w111, none, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w15320, some w9402, none, none, none, none,
  none, some w308, some w169, some w1218, some w11510, some w9403, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, some w7809, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11162, some w14836,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4549
]
private def group14_pathWords45 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 434923674145, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27182929953, 0, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 23211909906, 27182729634, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41381475924, 45501986388, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41381487429, 45501986661, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 2587260961, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2586342964, 2843883092, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719180681
]⟩

private def group14_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002255911, group14_pathWords45, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group14_pathWords45.checked 18039002255911 = true from checked_of_cells (cells := group14_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4631, some w84, some w627, none, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, some w25,
  none, some w322, none, none, none, none, none, none, none, none, some w77, none,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, some w967,
  none, some w2314, none, none, none, none, none, none, some w74, some w3435, some w260, some w32895,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w202, some w2668, none, some w526,
  some w80, some w2764, none, none, some w183, some w51, some w203, some w692, some w1619, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1789, none, none, some w3068, none, none, none,
  none, none, some w264, some w168, none, some w1522, some w1921, some w2399, none, none, none, none,
  none, some w308, some w169, some w5833, some w1922, some w29912, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w385,
  some w2213, some w2028, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, some w17713, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11146, some w5509, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w9154
]
private def group14_pathWords46 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371317184545, 434991899425, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 434991899155, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 0, 728031774565, 0, 0, 0, 0,
  0, 0, 517981942870, 591129703510, 662249698390, 728031786070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 22675039009, 27182929953, 0, 36344969761,
  40926266145, 43827755041, 0, 0, 14049315234, 18630613554, 22675038994, 27186993714, 31763704194,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27186993699,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 36945753684, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606469, 41390606149, 45501986629, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 40837006695, 45502121319, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 2587129889, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2552312918, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719172489
]⟩

private def group14_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002513959, group14_pathWords46, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group14_pathWords46.checked 18039002513959 = true from checked_of_cells (cells := group14_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w11672, some w627, none, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w1162,
  none, some w426, some w62, some w1191, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, some w1245, none, some w7512,
  none, none, none, none, none, none, none, some w81, none, some w325, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w302, some w10164, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w303, some w1619, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1121, none, none, some w3068, none, none, none,
  none, none, some w1599, some w168, none, some w1522, some w1921, some w2399, none, none, none, none,
  none, some w308, some w169, some w1218, some w282, some w9403, none, none, none, none, none, none,
  some w336, some w174, some w7952, some w1356, none, none, none, none, none, none, none, some w1521,
  some w2213, some w6185, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3130, none, none, some w12668, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w5509, none, none, none, none,
  none, none, none, none, none, some w9184
]
private def group14_pathWords47 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443794757665, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 591129704020, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 0, 728031774070, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27238441761, 31477897249, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27238441746, 31763704194,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27238441491,
  0, 0, 41381487939, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 36945753684, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945606501, 41390606181, 45501986661, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41381475414, 45501985878, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 40837006695, 45501985879, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1985231393,
  0, 0, 2739238945, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2843882582, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843882583
]⟩

private def group14_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039002776103, group14_pathWords47, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group14_pathWords47.checked 18039002776103 = true from checked_of_cells (cells := group14_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w265, none, none, none, none, none, none, none, none, some w66, some w10407, none,
  some w11744, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w10446, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w11247, some w10109, some w3821, some w14, some w245, some w15098, some w526,
  some w80, some w1750, none, none, some w183, some w51, some w15, some w258, some w708, none, some w85, some w1749,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, some w1374, some w1143, some w13121, none, none, none, none, none,
  none, some w308, some w169, none, some w18935, some w19031, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w19030, none, none, none, none, none, none, none, none, some w11498, some w161,
  none, none, none, none, none, none, none, none, none, some w11546, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, some w3955, none, some w4544, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4542, none, some w24840, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2434
]
private def group14_pathWords48 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 507631016005, 0, 661982181445, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982172295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11433956913, 14584158753, 18093742625, 23211909921, 27188110113, 32285014561, 36344969761,
  40926266145, 45504357153, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45504357138, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373880404, 36945606228, 41373886340, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41376184389, 43506890821, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43506881671, 0,
  0, 0, 0, 0, 0, 0, 0, 41373885768, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506881673, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 2017813281,
  0, 2554684193, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493, 0, 2587260997, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586002791
]⟩

private def group14_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014707751, group14_pathWords48, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group14_pathWords48.checked 18039014707751 = true from checked_of_cells (cells := group14_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w10367, some w11630, some w3, some w137, none, some w132, none, none, none, none, none,
  some w6534, some w2, some w136, none, some w131, none, some w11733, some w7022, none, none, none, some w25,
  some w744, none, some w921, none, some w11732, some w9506, none, none, none, none, some w11649, none,
  none, some w311, none, none, none, none, none, none, none, some w11670, some w30807, some w3310,
  some w19795, none, none, none, none, none, none, none, some w11683, none, some w5909, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w25765, some w25931, some w340, some w2440, some w245, some w2670, none,
  none, none, none, none, some w18070, some w359, some w2536, some w258, some w2669, some w12971, some w9338, some w9406,
  none, none, none, some w1463, some w9218, some w1373, some w10168, some w12970, some w11475, some w11619, none, none,
  none, none, some w14972, some w15021, none, some w2296, some w928, none, none, none, none, none,
  none, some w15020, some w12894, some w13028, some w6501, some w29214, none, none, none, none, none, none,
  some w27045, none, some w18958, some w9382, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11502, some w5861,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, some w23470, none,
  some w1702, none, some w17413, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7254, none, some w17414, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23939
]
private def group14_pathWords49 : PathTable 10 := ⟨#[
  0, 153167877745, 217592387185, 298089816865, 362514326305, 0, 508224447265, 0, 0,
  0, 0, 0, 251662788370, 298089816850, 362514326290, 0, 508224447250, 0,
  653999412130, 728069730610, 0, 0, 0, 298089816595, 362514326035, 0, 508224446995,
  0, 653999411875, 728069730595, 0, 0, 0, 0, 371266333060, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  442703190085, 486181274725, 591147398725, 662265365605, 0, 0, 0, 0, 0,
  0, 0, 486181274710, 0, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992625, 13599524465, 18916942625, 23161578273, 27188110113, 31751512865, 0,
  0, 0, 0, 0, 15728928530, 18916942610, 23161578258, 27188110098, 31751512850,
  35524121506, 40874963250, 45504358162, 0, 0, 0, 18916942355, 23161578003, 27188109843,
  31751512595, 35524121251, 40874963235, 45504358163, 0, 0, 0, 0, 23204112772,
  27668949380, 0, 36945622612, 41391584852, 0, 0, 0, 0, 0,
  0, 27668420677, 30386329669, 36945622597, 41391584837, 43790074981, 0, 0, 0,
  0, 0, 0, 30386329670, 0, 41391585350, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41374147912, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983058033, 0, 1418306337, 0, 1984469537,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1418306067,
  0, 1984469539, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1898616901
]⟩

private def group14_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014744583, group14_pathWords49, 3, [0, 2, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group14_pathWords49.checked 18039014744583 = true from checked_of_cells (cells := group14_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, some w490,
  some w13338, none, some w13418, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, some w13417, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w12802, some w14, some w245, some w3061, some w526,
  some w80, some w141, none, none, some w183, some w51, some w15, some w258, some w708, none, some w85, some w142,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, some w1322, none, some w15318, some w15366, none, none, none, none,
  none, some w752, some w169, none, some w4004, some w2451, none, none, none, none, none, none,
  some w862, some w174, some w3678, some w15365, none, none, none, none, none, none, none, some w1053,
  some w167, none, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, some w23385, none, some w9974,
  none, none, some w3130, none, none, none, none, none, none, some w14500, none, none,
  some w24033, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group14_pathWords50 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508199872900, 0, 661982111620, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982103670, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 19451427361, 23211909921, 27188110113, 31764027937, 36344969761,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373871444, 0, 41376114564, 43506820996, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373878390, 43506813046, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 714622257, 0, 1215714081, 0, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 1215714066, 0, 0,
  1985251746, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group14_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014703911, group14_pathWords50, 3, [0, 1, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords50.checked 18039014703911 = true from checked_of_cells (cells := group14_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w24, some w8000, some w1798, some w9423, some w1591, some w132, none, some w110, some w13, none, none,
  none, some w1797, some w9422, some w1590, some w131, none, none, some w12, none, none, none, some w5316,
  some w30465, some w9430, some w921, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, none, none, none, none, none, none, none, some w66, some w1405, some w8704,
  some w1910, none, none, none, none, none, none, none, some w74, some w1245, some w15676, none,
  none, none, none, none, none, none, none, some w8053, none, none, none, none,
  none, none, none, none, none, none, some w8070, none, none, none, none, none,
  none, none, none, none, none, some w8079, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w2440, some w245, some w2750, some w526,
  some w80, some w973, none, none, some w25947, some w273, some w2536, some w258, some w3158, none, some w85, some w993,
  none, none, none, some w1052, some w9218, some w1373, some w9249, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, none, none, none, none, none, none,
  none, some w308, some w169, some w4161, some w4004, some w2451, none, none, none, none, none, none,
  some w1847, some w174, some w18933, some w15363, none, none, none, none, none, none, none, some w1521,
  some w28650, none, none, none, none, none, none, none, none, none, some w1622, some w28986,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w11159, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group14_pathWords51 : PathTable 10 := ⟨#[
  0, 182946518065, 225040701985, 302116348705, 375348896545, 443799937825, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 302116348690, 375348896530, 443799937810, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 302116348435, 375348896275, 443799937555, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 517981942885, 591129691765, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982054230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982045560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108078985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23161578273, 27188110113, 31483077409, 36344969761,
  40926266145, 45507494689, 0, 0, 14065043874, 18648507154, 23161578258, 27188110098, 31483077394,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23161578003, 27188109843,
  31483077139, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945605733, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 41376057174, 43506763606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373877847, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506754936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2585867365, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group14_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039015236135, group14_pathWords51, 3, [4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords51.checked 18039015236135 = true from checked_of_cells (cells := group14_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w10367, some w11630, some w3, none, some w1591, some w132, none, none, none, none, none,
  some w6534, some w2, none, some w1590, some w131, none, some w11733, some w7022, none, none, none, some w25,
  none, some w9430, some w921, none, some w11732, some w9506, none, none, none, none, some w11649, some w30591,
  none, some w311, some w598, none, none, none, none, none, none, some w11670, none, none,
  none, none, none, none, none, none, none, none, some w11683, none, some w5909, none,
  none, none, none, none, none, none, none, none, some w5359, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w25764, some w25930, some w274, some w14, some w245, some w2750, none,
  none, none, none, none, some w26096, some w273, some w15, some w258, some w3158, some w12971, some w9338, some w9406,
  none, none, none, some w1052, some w111, some w1373, some w9249, some w12970, some w11475, some w11619, none, none,
  none, none, some w14972, some w26759, none, some w2296, some w928, some w1009, none, none, none, none,
  none, some w15020, some w12894, some w958, some w7956, none, none, none, none, none, none, none,
  some w15063, some w28080, some w5283, some w9382, none, none, none, none, none, none, none, none,
  some w28729, some w8604, none, none, none, none, none, none, none, none, some w11502, some w5861,
  none, none, none, none, none, none, none, none, none, some w9370, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3950, none, some w1385, none, none,
  some w17649, none, none, none, none, none, none, some w23861, none, none, some w7807, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24765
]
private def group14_pathWords52 : PathTable 10 := ⟨#[
  0, 153167877745, 217592387185, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  0, 0, 0, 251662788370, 298089816850, 0, 443799937810, 508224447250, 0,
  653999412130, 728069730610, 0, 0, 0, 298089816595, 0, 443799937555, 508224446995,
  0, 653999411875, 728069730595, 0, 0, 0, 0, 371266333060, 435690842500,
  0, 591147398740, 662265427540, 0, 0, 0, 0, 0, 0,
  442703190085, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 486181274710, 0, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 662265415015, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572992369, 13599524209, 18648507169, 23211909921, 27188110113, 31483077409, 0,
  0, 0, 0, 0, 15728924434, 18648507154, 23211909906, 27188110098, 31483077394,
  35524121506, 40874963250, 45504358162, 0, 0, 0, 18648506899, 23211909651, 27188109843,
  31483077139, 35524121251, 40874963235, 45504358163, 0, 0, 0, 0, 23204112772,
  27230644612, 0, 36945622612, 41391584852, 43790136916, 0, 0, 0, 0,
  0, 27668420677, 30386329669, 36946712421, 41391585349, 0, 0, 0, 0,
  0, 0, 0, 30377870422, 36946712406, 41391588438, 43790074966, 0, 0,
  0, 0, 0, 0, 0, 0, 41391588439, 43790124391, 0,
  0, 0, 0, 0, 0, 0, 0, 41374147912, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43511075977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411171, 0,
  1737073171, 0, 0, 2554685203, 0, 0, 0, 0, 0,
  0, 1729276292, 0, 0, 2585884244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585887830
]⟩

private def group14_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039017357831, group14_pathWords52, 3, [2, 3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group14_pathWords52.checked 18039017357831 = true from checked_of_cells (cells := group14_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w132, none, some w110, some w13, none, none,
  none, some w2, none, none, some w131, none, none, some w12, none, none, none, some w25,
  none, none, some w921, none, none, none, none, none, none, none, some w77, none,
  some w72, none, none, none, none, none, none, none, none, some w66, some w2455, none,
  some w2226, some w154, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w2464, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w1501, some w14, some w245, some w3061, some w1286,
  some w80, some w10359, none, none, some w183, some w51, some w15, some w258, some w708, none, some w85, some w204,
  none, none, none, some w158, some w111, some w1373, some w2020, none, none, some w3298, none, none,
  none, none, some w264, some w168, some w582, some w266, some w4609, some w1196, none, none, none, none,
  none, some w308, some w169, none, some w1182, some w2128, none, none, none, none, none, none,
  some w336, some w174, some w3678, none, none, none, none, none, none, none, none, some w385,
  some w167, some w13251, none, none, none, none, none, none, none, none, some w3165, some w161,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23584,
  none, none, some w3130, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1788
]
private def group14_pathWords53 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 507363629125, 0, 662249568325, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18162939425, 23211909921, 27188110113, 31764027937, 36946859553,
  40926266145, 45504356913, 0, 0, 14049315234, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 0, 45504356883, 0, 0, 0, 0, 23211909684,
  27793170740, 32373941844, 36946650708, 41390598020, 45507551540, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 45504205415, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215703601, 0, 0, 1985231393,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023366964
]⟩

private def group14_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014705703, group14_pathWords53, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords53.checked 18039014705703 = true from checked_of_cells (cells := group14_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w132, none, some w614, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, some w25,
  none, none, some w921, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w209, some w14, some w245, some w3061, some w1375,
  some w79, some w41, none, none, some w17, some w51, some w15, some w258, some w708, none, none, none,
  none, none, none, some w158, some w111, some w1373, some w2020, none, some w16, some w3298, none, none,
  none, none, some w73, some w22, some w582, some w266, some w4609, none, none, none, none, none,
  none, some w87, some w21, none, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7970, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, some w9124, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, none, some w24777, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group14_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508224447265, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 508224446995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630613537, 23211909921, 27188110113, 31764027937, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 0, 0, 0, 0, 0, 18630613539, 23211909651, 27188109843,
  31764027939, 0, 40926265875, 45504356883, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41390598020, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 2017813041,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 0, 2586212421, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group14_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039014705687, group14_pathWords54, 3, [0, 4, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group14_pathWords54.checked 18039014705687 = true from checked_of_cells (cells := group14_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w1301, some w84, some w132, none, some w110, some w13, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w12, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, some w215, none, none, none, none, none, none, some w66, none, some w967,
  some w15679, none, none, none, none, none, none, none, some w74, none, some w898, none,
  none, none, none, none, none, none, none, some w81, some w4861, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1318, some w202, some w245, some w10173, some w526,
  some w80, some w449, none, none, some w183, some w51, some w203, some w258, some w708, none, some w85, some w204,
  none, none, none, some w158, some w1120, some w1373, some w2020, none, none, none, none, none,
  none, none, some w264, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, some w3282, some w6152, some w19035, none, none, none, none, none, none,
  some w336, some w174, some w7951, some w7964, none, none, none, none, none, none, none, some w385,
  some w167, some w7963, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, some w1703, none, none, some w6409, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1614, none, none, some w17692, none, none, none,
  none, none, none, none, none, none, some w1670
]
private def group14_pathWords55 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 371322364705, 434991899425, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 591129692005, 661982300005, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982311510, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630588961, 22675039009, 27188110113, 31764003361, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 22675038994, 27188110098, 31764027954,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 22675038739, 27188109843,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36945741669, 41373894469, 43507009381, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41376314454, 43507020886, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 1699185441, 0,
  0, 2557753889, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073477, 0, 0, 2586019653, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2585867350
]⟩

private def group14_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023354407, group14_pathWords55, 3, [0, 4, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group14_pathWords55.checked 18039023354407 = true from checked_of_cells (cells := group14_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w883, some w3177, some w697, some w19408, some w7446, some w8029, none, none, some w208, none, none,
  none, none, none, none, none, none, none, some w207, none, none, none, some w25,
  some w6538, some w322, some w921, none, none, none, none, none, none, none, some w11648, none,
  some w265, none, none, none, none, none, none, none, none, some w10393, some w10407, some w1059,
  some w11744, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w798, some w10446, none, none, none,
  none, none, none, none, none, none, some w1511, none, none, none, none, none,
  none, none, none, none, none, some w1779, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10109, some w209, some w26471, none, some w3061, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w158, some w1120, none, some w2020, none, none, none, none, none,
  none, none, some w14970, none, some w1374, none, none, none, none, none, none, none,
  none, none, some w27168, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w9958, some w14498,
  some w3952, none, some w3955, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9099, some w7254, none, some w17401, none,
  none, none, none, none, none, none, some w23705, none, some w23996, none, none, none,
  none, none, none, none, none, none, some w24141
]
private def group14_pathWords56 : PathTable 10 := ⟨#[
  0, 182946387505, 233345423905, 298089816625, 371322364465, 434991899185, 508224447025, 0, 0,
  728118944545, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 728118944530, 0, 0, 0, 298089816595, 371322364435, 434991899155, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 370192062580, 0,
  517981943380, 0, 0, 0, 0, 0, 0, 0, 0,
  425514862405, 507631016005, 591129700165, 661982181445, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129699655, 661982172295, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982172280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696110106505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 14584158753, 18630613537, 23207647777, 0, 31764027937, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18630613539, 22675038739, 0,
  31764027939, 0, 0, 0, 0, 0, 0, 0, 23138572404,
  0, 32373880404, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31728506949, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 913873441, 1200202289, 1418158881, 0, 2017813281,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1200202259, 1418306067,
  0, 1955176979, 0, 0, 0, 0, 0, 0, 0,
  1446160772, 0, 1983031684, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367525
]⟩

private def group14_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17764137062919, group14_pathWords56, 2, [0, 2, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group14_pathWords56.checked 17764137062919 = true from checked_of_cells (cells := group14_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w1591, some w132, none, some w110, some w13, none, none,
  none, some w2, none, some w1590, some w131, none, none, some w12, none, none, none, some w25,
  none, some w9430, some w921, none, none, none, none, none, none, none, some w77, some w1162,
  none, none, some w215, none, none, none, none, none, none, some w66, none, none,
  some w1910, none, none, none, none, none, none, none, some w74, some w1245, some w15676, none,
  none, none, none, none, none, none, none, some w81, some w4861, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1500, some w1899, some w274, some w14, some w245, some w2750, some w526,
  some w80, some w973, none, none, some w183, some w273, some w15, some w258, some w3158, none, some w85, some w993,
  none, none, none, some w1052, some w111, some w1373, some w9249, none, none, none, none, none,
  none, none, some w1599, some w168, none, none, some w1587, some w1130, none, none, none, none,
  none, some w308, some w169, none, some w1160, some w2451, none, none, none, none, none, none,
  some w336, some w174, some w6151, some w15363, none, none, none, none, none, none, none, some w1521,
  some w28656, some w7963, none, none, none, none, none, none, none, none, some w1622, some w161,
  none, none, none, none, none, none, none, none, none, some w1822, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w8391, some w2737, none, some w2738, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4750, none, some w1670, none, none, none, none, none,
  none, none, none, none, some w24754
]
private def group14_pathWords57 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 443799937825, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 443799937810, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 443799937555, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 435815063860,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 591129691510, 661982054230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982299495, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434153009, 14050433569, 18648507169, 23211909921, 27188110113, 31483077409, 36344969761,
  40926266145, 45507494689, 0, 0, 14049315234, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 40926266130, 45507494674, 0, 0, 0, 18648506899, 23211909651, 27188109843,
  31483077139, 0, 0, 0, 0, 0, 0, 0, 23498203444,
  27793170740, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41373894501, 43506763621, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 41373893718, 43506763606, 0, 0,
  0, 0, 0, 0, 0, 36945605719, 41373893719, 43507008871, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1702380321, 1985250081,
  0, 2557821729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371862, 0, 2585867350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2585867351
]⟩

private def group14_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039023616551, group14_pathWords57, 3, [0, 5, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 42
  validPaths := (show group14_pathWords57.checked 18039023616551 = true from checked_of_cells (cells := group14_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w704, some w989, some w5067, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w633, none, some w2365, some w1113, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w10119, some w14, some w3830, some w275, some w526,
  some w80, some w1037, none, none, some w183, some w51, some w15, some w1763, some w289, none, some w85, some w204,
  none, none, none, some w158, some w111, some w3273, some w1158, none, none, some w176, none, none,
  none, none, some w264, some w1571, some w2256, some w1143, some w1554, some w2175, none, none, none, none,
  none, some w146, some w169, none, some w8578, some w897, none, none, none, none, none, none,
  some w10189, some w174, some w2151, some w1793, none, none, none, none, none, none, none, some w11442,
  some w167, some w7431, none, none, none, none, none, none, none, none, some w11508, some w161,
  none, none, none, none, none, none, none, none, none, some w11561, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w5219, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6411, some w12729,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group14_pathWords58 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361691126305, 444690810145, 507684362785, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  508292636980, 0, 661982181460, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18664012321, 23211909921, 27788589601, 31768290081, 36344969761,
  40926266145, 45507564081, 0, 0, 14049315234, 18630613554, 23211909906, 27793175634, 31768290066,
  0, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 27793171779,
  31768289811, 0, 0, 45507564051, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36945606228, 40926257460, 45507564084, 0, 0, 0, 0,
  0, 27793174821, 32373871429, 0, 41373886341, 45507555621, 0, 0, 0,
  0, 0, 0, 32373888054, 36945605718, 41390594166, 43506751606, 0, 0,
  0, 0, 0, 0, 0, 36945871719, 41373877607, 45505188711, 0,
  0, 0, 0, 0, 0, 0, 0, 41378133624, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43574847369, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2555656737, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891124, 2844074292, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group14_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031485095, group14_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group14_pathWords58.checked 18039031485095 = true from checked_of_cells (cells := group14_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w974, some w100, some w59, none, some w695, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w490,
  some w112, none, some w2365, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, none, some w309, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w10119, some w14, some w2806, some w275, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w289, none, some w3680, some w142,
  none, none, none, some w158, some w111, some w2597, some w1158, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, some w1143, some w162, some w2550, none, none, none, none,
  none, some w752, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w11381, some w23, some w7399, some w2303, none, none, none, none, none, none, none, some w13031,
  some w2393, some w4183, none, none, none, none, none, none, none, none, some w13123, some w37,
  none, none, none, none, none, none, none, none, none, some w13165, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2735,
  none, none, none, none, some w772, some w2962, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7274, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group14_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361491887665, 444690813985, 517983327265, 0, 662338819105,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690731860,
  508292641060, 0, 661982181460, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728085173095, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18664012321, 23211909921, 26752865313, 31768290081, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 31768290066,
  0, 41396176194, 45507564306, 0, 0, 0, 18630613539, 23211909651, 27793171539,
  31768289811, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 36945606228, 40926261540, 45505458468, 0, 0, 0, 0,
  0, 27793170741, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373884214, 36946650198, 41373882486, 45505323318, 0, 0,
  0, 0, 0, 0, 0, 36945810279, 40890405735, 45505323879, 0,
  0, 0, 0, 0, 0, 0, 0, 41377150584, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43559118729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166500641, 0, 0, 0,
  0, 2557891361, 2844091169, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555785508, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group14_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031485207, group14_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 45
  validPaths := (show group14_pathWords59.checked 18039031485207 = true from checked_of_cells (cells := group14_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w823, none, some w431, none, some w2701, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w490,
  some w633, none, some w757, some w4041, none, none, none, none, none, some w66, none, none,
  none, some w154, none, none, none, none, none, none, some w74, none, some w812, none,
  none, none, none, none, none, none, none, some w81, none, some w433, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w11265, some w14, some w3830, some w275, some w1286,
  some w80, some w141, none, none, some w183, some w51, some w15, none, some w289, none, some w85, some w142,
  none, none, none, some w158, some w111, none, some w1158, none, some w15319, none, none, none,
  none, none, some w264, some w1571, some w2256, some w266, some w28689, some w10363, none, none, none, none,
  none, some w752, some w169, none, some w1182, some w919, none, none, none, none, none, none,
  some w862, some w174, some w7399, some w8635, none, none, none, none, none, none, none, some w1053,
  some w9340, some w7993, none, none, none, none, none, none, none, none, some w1129, some w161,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w772, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12608, some w12731,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4124
]
private def group14_pathWords60 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361760323105, 0, 517983196705, 0, 662303176225,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690731860,
  508292636980, 0, 662249568340, 728120824660, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 661982042230, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 728085238375, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18162931233, 23211909921, 27788589601, 31768290081, 36946859553,
  40926266145, 45507564321, 0, 0, 14049315234, 18630613554, 23211909906, 0, 31768290066,
  0, 40926266130, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  31768289811, 0, 41379398979, 0, 0, 0, 0, 0, 23211909684,
  27256299828, 31768289844, 36946650708, 41379398964, 45505454388, 0, 0, 0, 0,
  0, 27793170741, 32373871429, 0, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373871446, 36945605718, 41373882486, 45505327398, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 40890471015, 45505253991, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557891361, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781428, 2844090932, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2719171977
]⟩

private def group14_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039031483175, group14_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group14_pathWords60.checked 18039031483175 = true from checked_of_cells (cells := group14_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w13329, some w1363, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, some w25,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w215, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w1971, some w275, some w1375,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w2168, some w289, none, some w267, none,
  none, none, none, some w1052, some w111, some w7327, some w1158, none, some w16, some w333, none, none,
  none, none, some w432, some w406, some w2538, none, some w1587, some w1130, none, none, none, none,
  none, some w87, some w21, none, some w1160, none, none, none, none, none, none, none,
  some w96, some w23, some w7950, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1411, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group14_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793709105, 508218218545, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27741758241, 31768290081, 36344965681,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27741758226, 31768290066,
  0, 41398265154, 0, 0, 0, 0, 18648506899, 23211909651, 27741757971,
  31768289811, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27256303908, 31551271204, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41373894486, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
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
  0, 2735883657
]⟩

private def group14_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039040393751, group14_pathWords61, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group14_pathWords61.checked 18039040393751 = true from checked_of_cells (cells := group14_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, some w989, some w15587, none, some w110, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, some w25,
  none, none, none, none, none, none, none, none, none, none, some w77, some w109,
  some w1698, none, none, some w1113, none, none, none, none, none, some w66, some w1557, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w213, some w342, some w14, some w18376, some w1644, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w15, some w1763, some w18453, none, some w85, some w1358,
  none, none, none, some w1431, some w111, some w3273, some w18452, none, none, some w176, none, none,
  none, none, some w1968, some w168, some w2389, none, some w1554, some w19300, none, none, none, none,
  none, some w146, some w1945, none, none, none, none, none, none, none, none, none,
  some w159, some w174, none, none, none, none, none, none, none, none, none, some w200,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, some w17200, none, some w9095,
  none, none, none, none, none, some w1119, none, none, none, some w6044, none, none,
  none, none, none, some w12735, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w25727
]
private def group14_pathWords62 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 444690810145, 509115319585, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 444690797140,
  509115306580, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 15729124641, 18631729953, 23211909921, 28078982433, 32373949729, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23211909906, 27793175634, 31819707474,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23211909651, 27793171779,
  31819703619, 0, 0, 45507564051, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 40926257460, 45506437428, 0, 0, 0, 0,
  0, 27793174821, 31819706661, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627612209, 0, 1164483105, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 1164483122, 0, 0,
  0, 0, 0, 2844152882, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844152372
]⟩

private def group14_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039065035431, group14_pathWords62, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group14_pathWords62.checked 18039065035431 = true from checked_of_cells (cells := group14_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group14_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w137, none, some w132, none, some w110, some w13, none, none,
  none, some w2, some w136, none, some w131, none, none, some w12, none, none, none, some w25,
  some w744, none, some w921, none, none, none, none, none, none, none, some w77, none,
  none, none, none, none, none, none, none, none, none, some w66, some w1557, none,
  some w1910, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w1716, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w1844, some w2116, some w342, some w2440, some w245, some w2670, some w526,
  some w80, some w1334, none, none, some w183, some w349, some w2536, some w258, some w2669, none, some w85, some w1358,
  none, none, none, some w1431, some w9218, some w1373, some w10168, none, none, none, none, none,
  none, none, some w1968, some w168, some w2389, none, none, none, none, none, none, none,
  none, some w2332, some w169, some w4161, some w4004, some w2451, none, none, none, none, none, none,
  some w1847, some w174, some w3678, none, none, none, none, none, none, none, none, some w1979,
  some w167, some w2548, none, none, none, none, none, none, none, none, some w1904, some w161,
  none, none, none, none, none, none, none, none, none, some w1998, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, some w1499, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4542
]
private def group14_pathWords63 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 362514326305, 0, 508224447265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 508224447250, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 362514326035, 0, 508224446995,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 509115241285, 0, 661982054245, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 661982041735, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434087473, 14049384993, 18631729953, 23161578273, 27188110113, 31751512865, 36344969761,
  40926266145, 45506446113, 0, 0, 14049315234, 18631729938, 23161578258, 27188110098, 31751512850,
  0, 40926266130, 45506446098, 0, 0, 0, 18631729683, 23161578003, 27188109843,
  31751512595, 0, 0, 0, 0, 0, 0, 0, 23229767988,
  27793170740, 31819702580, 0, 0, 0, 0, 0, 0, 0,
  0, 28078904133, 32373871429, 36945605733, 41376057189, 43506763621, 0, 0, 0,
  0, 0, 0, 32373871430, 36945605718, 41373878390, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605735, 41373877607, 43506751111, 0,
  0, 0, 0, 0, 0, 0, 0, 41373877608, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506751113, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 2019902241,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023367493
]⟩

private def group14_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039081820711, group14_pathWords63, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group14_pathWords63.checked 18039081820711 = true from checked_of_cells (cells := group14_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch94 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group14_seed0, group14_seed1, group14_seed2, group14_seed3, group14_seed4, group14_seed5, group14_seed6, group14_seed7, group14_seed8, group14_seed9, group14_seed10, group14_seed11, group14_seed12, group14_seed13, group14_seed14, group14_seed15, group14_seed16, group14_seed17, group14_seed18, group14_seed19, group14_seed20, group14_seed21, group14_seed22, group14_seed23, group14_seed24, group14_seed25, group14_seed26, group14_seed27, group14_seed28, group14_seed29, group14_seed30, group14_seed31, group14_seed32, group14_seed33, group14_seed34, group14_seed35, group14_seed36, group14_seed37, group14_seed38, group14_seed39, group14_seed40, group14_seed41, group14_seed42, group14_seed43, group14_seed44, group14_seed45, group14_seed46, group14_seed47, group14_seed48, group14_seed49, group14_seed50, group14_seed51, group14_seed52, group14_seed53, group14_seed54, group14_seed55, group14_seed56, group14_seed57, group14_seed58, group14_seed59, group14_seed60, group14_seed61, group14_seed62, group14_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
