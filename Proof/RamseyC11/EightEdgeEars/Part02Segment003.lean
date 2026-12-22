module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part02Segment002


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group5_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w666, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w3526, some w2387, some w3157, some w27688,
  some w79, some w41, none, none, some w17, some w359, some w3525, some w2386, some w3156, some w27687, none, none,
  none, none, none, none, some w2970, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w896, some w10326, none, none, none, none, none, none,
  some w321, some w23, none, some w7968, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4758
]
private def group5_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22672941857, 26970006305, 31229322017, 36312818465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22672941842, 26970006290, 31229322002,
  36312818450, 0, 0, 0, 0, 0, 0, 23245308435, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390589797, 43793221989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735884133
]⟩

private def group5_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149177879, group5_pathWords0, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords0.checked 17910149177879 = true from checked_of_cells (cells := group5_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w666, none, some w6223, none, none,
  some w26, some w2, none, some w83, none, some w665, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, some w905, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17991, none, none, none, some w2075, none, some w18695,
  none, some w29862, none, none, none, none, none, some w692, none, some w6927, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w90, none, some w943, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11036, none, none,
  none, some w149, none, some w1296, none, some w25619, none, none, none, none, none, some w312,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w11178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 591146415190, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10541767217, 0, 0, 0, 27186993713, 0, 36881855025,
  0, 45471789617, 0, 0, 0, 0, 0, 27186993714, 0,
  36311570994, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 36946711638, 0, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663315777, 0, 0, 0, 1737073441, 0,
  2271847201, 0, 2841986849, 0, 0, 0, 0, 0, 1737073426,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2735895638, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149235215, group5_pathWords1, 2, [0, 1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords1.checked 17910149235215 = true from checked_of_cells (cells := group5_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, some w905, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w32455, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w17991, some w26089, some w4137, some w3526, some w2075, some w3157, some w18695,
  some w79, some w41, none, none, some w17, some w51, some w3525, some w692, some w3156, some w6927, none, none,
  none, none, none, some w2743, some w2970, some w277, some w297, some w27987, some w16, some w29861, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, some w896, some w5858, none, none, none, none, none, none,
  some w96, some w23, some w4611, some w7968, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29129, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, some w3813,
  none, none, none, none, none, none, none, some w631, none, some w4758, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group5_pathWords2 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389283480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10541767217, 15726888737, 18632700465, 22672941857, 27186993713, 31229322017, 36881855025,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 0, 0, 0, 0, 0, 18632700435, 23245308435, 27181681059,
  32369885715, 36881854995, 40926265875, 45471789587, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390589797, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390601302, 43774146710, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774330217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2735884133, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group5_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149235223, group5_pathWords2, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords2.checked 17910149235223 = true from checked_of_cells (cells := group5_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w31356, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w32517,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w32516, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25762, some w130, some w18104, some w14, some w302, none, some w18601,
  none, none, none, none, some w26090, some w18103, some w15, some w303, some w1846, some w18600, some w124, some w88,
  none, none, none, none, none, some w26990, some w1817, some w27998, some w123, some w93, none, none,
  none, none, some w26537, some w82, some w27131, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, some w3166, some w29149, none, none, none, none, none, none, none, some w1552,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w29199, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23978, some w6857, none, some w6867, none, none, none, none,
  none, none, none, some w24443, none, some w936, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group5_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 581273530900, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 700637870230, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637869720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572873537, 15729124673, 18646410017, 23211909921, 27238441761, 0, 36329595681,
  0, 0, 0, 0, 15727023122, 18646410002, 23211909906, 27238441746, 32369885490,
  36329595666, 40926265650, 45507564562, 0, 0, 0, 0, 0, 28327624995,
  32369885475, 36884005155, 40926265635, 45507564563, 0, 0, 0, 0, 23464653332,
  27793175060, 31517717012, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391572342, 43776309398, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866857, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967209110, 2309166166, 0, 2736866678, 0,
  0, 0, 0, 0, 0, 0, 2309166167, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group5_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149431823, group5_pathWords3, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords3.checked 17910149431823 = true from checked_of_cells (cells := group5_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w884, some w2308, some w10426, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w30207,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w3707, some w5898, some w2920, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, some w3090, none,
  none, none, none, none, none, none, none, some w6, none, some w32490, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w32489, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w9204, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w10179, none, some w4613, some w1132,
  none, none, none, none, some w26335, none, some w297, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, some w282, some w29878, none, none, none, none, none, none,
  some w479, some w23, none, some w6172, none, none, none, none, none, none, none, some w662,
  some w35, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w8454
]
private def group5_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690801745, 516005730865, 581592884305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 296663607715, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508168935460, 581592883540, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662252562550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700436351335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436350825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 17858730545, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31837066562,
  0, 41390794626, 45507563826, 0, 0, 0, 0, 21785700771, 0,
  32369885715, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 41390606181, 45474128661, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 43777271926, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841973540
]⟩

private def group5_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153101911, group5_pathWords4, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group5_pathWords4.checked 17910153101911 = true from checked_of_cells (cells := group5_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1607, some w1039, some w62, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w9204, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w12784, some w3970, none, some w297, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5543, some w503, some w584, some w326, none, none, none, none,
  none, some w146, some w532, some w1819, some w282, none, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, some w3855, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428
]
private def group5_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  515953563220, 581592879700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17858730545, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18564475299, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774208391, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612
]⟩

private def group5_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153101975, group5_pathWords5, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords5.checked 17910153101975 = true from checked_of_cells (cells := group5_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w100, some w2308, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9204, some w14, some w483, some w4343, some w5823,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, some w2756, none, some w142,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1792, some w503, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w9399, none, none, none, none, none, none,
  some w96, some w23, some w2216, none, none, none, none, none, none, none, none, some w115,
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
private def group5_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444690813985, 516005730865, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17858730545, 23211909921, 27181750833, 31837082657, 34969393713,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32369881380, 36349554980, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 45474128181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41394907254, 0, 0, 0,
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

private def group5_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153102103, group5_pathWords6, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords6.checked 17910153102103 = true from checked_of_cells (cells := group5_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, some w62, none, none, none, none, none, none, some w4, some w4405, some w68,
  some w3723, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3569, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6886, some w9204, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2534, some w3970, none, some w297, none, some w16, some w6967, none, none,
  none, none, some w73, some w22, some w5815, some w503, some w5569, some w1506, none, none, none, none,
  none, some w87, some w532, some w1188, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w6515, none, none, none, none, none, none, none, none, some w5282, some w37,
  none, none, none, none, none, none, none, none, none, some w4011, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17466, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group5_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 507136016965, 581592879685, 662253830725, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662253683335, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728788833, 17858730545, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18623924643, 22591007139, 0,
  32369885715, 0, 40926265875, 45502191123, 0, 0, 0, 0, 23211909924,
  27793174820, 31696001060, 36349554980, 41390864420, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43778392711, 0,
  0, 0, 0, 0, 0, 0, 0, 41390855208, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778392713, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023100997, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group5_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153102871, group5_pathWords7, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group5_pathWords7.checked 17910153102871 = true from checked_of_cells (cells := group5_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w2308, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w4, some w31010, some w68,
  some w1101, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w359, some w15, none, none, none, none, none,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w11367, some w503, some w584, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w2547, some w2126, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, some w4618, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3509, none, some w2142, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group5_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 516005730865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 515953563205, 581592879685, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32249648724, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774142855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416209185, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group5_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153110039, group5_pathWords8, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords8.checked 17910153110039 = true from checked_of_cells (cells := group5_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w1370, some w2308, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w15714, none, none, none, some w1369,
  none, some w859, none, some w15620, none, some w0, none, none, none, none, some w7, none,
  some w1607, some w311, some w62, some w2134, none, none, none, none, none, some w4, none, some w68,
  none, some w32504, none, none, none, none, none, none, some w5, none, some w2132, some w789,
  none, none, none, none, none, none, none, some w31240, none, some w157, none, none,
  none, none, none, none, none, none, some w1987, some w15759, none, none, none, none,
  none, none, none, none, none, some w32505, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9204, none, none, none, some w5823,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w503, none, some w29170, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3413,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24414, none, some w25623,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25624
]
private def group5_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 434902833265, 516005730865, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700474549570, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  580127123875, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700472459845, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 559510299415, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 727548309880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700474082665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17858730545, 0, 0, 0, 34969393713,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349554980, 0, 43779528740, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305233700, 0, 2842104612, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842104616
]⟩

private def group5_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153134615, group5_pathWords9, 2, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords9.checked 17910153134615 = true from checked_of_cells (cells := group5_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells10 : List (Option (WordWitness 10)) := [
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
  none, none, some w2142, none, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords10 : PathTable 10 := ⟨#[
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
  0, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153167383, group5_pathWords10, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords10.checked 17910153167383 = true from checked_of_cells (cells := group5_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, some w107, none, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w1191, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, some w483, some w5001, some w5823,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, none, some w246, none, some w6176,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, some w27069, some w503, some w1921, some w2399, none, none, none, none,
  none, some w3832, some w532, some w3668, some w282, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w35, some w2992, none, none, none, none, none, none, none, none, some w1376, some w4829,
  none, none, none, none, none, none, none, none, none, some w29347, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, some w1296, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w8455, none, none, none, none, none, none,
  none, none, none, some w25627
]
private def group5_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 591152960545, 0,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 27181750833, 31047701537, 34969393713,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 0,
  36947060034, 0, 43881424194, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 30889514580, 36349554980, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 41390606181, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 41390589287, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43880957289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  2271847201, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842112296
]⟩

private def group5_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153232919, group5_pathWords11, 3, [0, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group5_pathWords11.checked 17910153232919 = true from checked_of_cells (cells := group5_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19380, none, some w2555, none, some w1561, some w11, none, none,
  none, some w2, none, none, some w15595, none, some w1396, none, none, none, none, none,
  some w15523, none, some w15592, none, none, some w0, none, none, none, none, some w7, none,
  some w15591, none, some w598, none, none, none, none, none, none, some w4, none, some w68,
  none, some w15760, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w4570, some w1297, none,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w18542, none, some w2026,
  none, none, none, some w26127, none, some w2167, some w297, some w27509, some w16, some w92, none, none,
  none, none, some w73, some w22, some w27287, some w503, some w2986, some w19270, none, none, none, none,
  none, some w87, some w532, some w1188, some w18838, some w15469, none, none, none, none, none, none,
  some w96, some w23, none, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w19266,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17468, none,
  none, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375557505, 0, 508217764225, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 515725944130, 0,
  662255920450, 0, 0, 0, 0, 0, 361339775395, 0, 515702614435,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515701904980, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727585993285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27181427073, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  34689606978, 0, 43780629826, 0, 0, 0, 17742391715, 0, 27181287843,
  32369885715, 34666277283, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32232871508, 36349554980, 41390995028, 45474124580, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 40391225925, 45474124357, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471769368,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023117859, 0, 0, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910151004695, group5_pathWords12, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords12.checked 17910151004695 = true from checked_of_cells (cells := group5_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w646, none, some w38, some w11, none, none,
  some w26, some w2, some w285, none, some w7460, none, some w354, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w1297, some w2809,
  some w79, some w283, none, none, some w17, some w51, some w15, some w1035, some w1846, some w7362, some w124, some w771,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, some w7989, none, none, none, none,
  none, some w239, some w7349, some w2978, some w7391, some w10354, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w2257,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2069
]
private def group5_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 516379005970, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32369885745, 35342668833,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 45474132500, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 36349555013, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843943237
]⟩

private def group5_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157296159, group5_pathWords13, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords13.checked 17910157296159 = true from checked_of_cells (cells := group5_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, some w32870, none, none,
  some w26, some w2, none, some w600, some w7460, some w6205, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w31025, some w1039, some w2842, some w580, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w12927, none,
  some w1727, some w1037, none, none, none, some w51, some w15, none, some w1846, some w7362, some w124, some w771,
  none, none, none, none, none, none, some w1817, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w8516, some w1272, some w1116, some w7989, none, none, none, none,
  none, some w146, some w7349, some w1819, some w7391, some w9400, none, none, none, none, none, none,
  some w159, some w90, none, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w13231,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, none, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7827
]
private def group5_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  727586121025, 0, 0, 251665994770, 298089816850, 0, 444690797650, 516379005970, 581592880210,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  516379005460, 581592879700, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32273687841, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  32369885475, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32369877780, 36349555220, 40926257940, 45474132500, 0, 0, 0, 0,
  0, 27793174821, 31834972485, 36349554981, 40391352645, 45474132261, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45471765048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 0, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2841977620
]⟩

private def group5_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157296271, group5_pathWords14, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords14.checked 17910157296271 = true from checked_of_cells (cells := group5_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w7460, none, some w354, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w31024, some w846,
  some w3091, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w18469, some w1067,
  some w2344, some w5875, none, none, none, some w51, some w15, none, some w1846, some w7362, some w124, some w771,
  none, none, none, some w1173, none, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w27308, some w1272, some w4818, some w7989, none, none, none, none,
  none, some w239, some w7349, some w27556, some w7391, some w5042, none, none, none, none, none, none,
  some w232, some w90, none, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w13231,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group5_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 516379005970, 0,
  662372242450, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 516378992965, 581592883525, 662372229445, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32273687873, 36946732353,
  41398265153, 45503112513, 0, 0, 0, 18630613554, 23211909906, 0, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 17488644515, 0, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32273687060, 36349555220, 41398264340, 45474132500, 0, 0, 0, 0,
  0, 27793174853, 31834972485, 35342655813, 40391352645, 43896938821, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471765048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group5_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157298191, group5_pathWords15, 3, [4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords15.checked 17910157298191 = true from checked_of_cells (cells := group5_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w646, none, some w38, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w18468, some w2809,
  some w3681, some w283, none, none, some w17, some w359, some w15, none, some w4152, none, some w267, none,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, some w2902, none, none, none, none,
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
  none, none, none, none, none, some w6432
]
private def group5_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32273687585, 35342668833,
  41398264865, 43896951841, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 2843944039
]⟩

private def group5_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157304343, group5_pathWords16, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords16.checked 17910157304343 = true from checked_of_cells (cells := group5_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w3097, none, none,
  some w26, some w2, none, some w636, some w7460, some w549, some w354, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w814, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, some w2185, some w506,
  none, none, none, none, none, none, none, some w31258, none, some w32613, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w32608, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w4137, some w14, none, some w27059, none,
  some w5024, none, none, none, some w9199, some w51, some w15, none, some w1846, some w7362, some w124, some w771,
  none, none, none, some w2743, some w26355, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w8479, some w82, some w18403, some w1272, some w1766, some w7989, none, none, none, none,
  none, some w8502, some w7349, some w6482, some w7391, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w679, none, none, none, none, none, none, none, some w10227,
  some w657, some w8623, none, none, none, none, none, none, none, none, some w9336, some w13231,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, some w398, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17625, some w25625, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group5_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728049870145, 0, 0, 251665994770, 298089816850, 0, 434886056050, 516379005970, 591146538610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662371963990, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 565482701095, 0, 702384783655, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702346773865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632700465, 23211909921, 0, 30660977985, 0,
  40855102785, 0, 0, 0, 13226121330, 18630613554, 23211909906, 0, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 18632700435, 22567938435, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23245300500,
  27793175060, 30622127700, 36349555220, 40853730900, 45474132500, 0, 0, 0, 0,
  0, 28327424325, 31834972485, 36883804485, 40391352645, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 40854701415, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 2557891602, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522092088,
  2842108216, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group5_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157361679, group5_pathWords17, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords17.checked 17910157361679 = true from checked_of_cells (cells := group5_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w3385, some w2208, some w14, none, some w27075, some w2809,
  some w1482, some w283, none, none, some w17, some w2246, some w15, none, some w4152, some w246, some w267, some w2221,
  none, none, none, none, none, none, some w297, none, some w16, some w92, none, none,
  none, none, some w3527, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w3832, some w2497, some w3668, some w2503, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w2981,
  some w170, some w2992, none, none, none, none, none, none, none, none, some w3542, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1296, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w8424, some w7296, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group5_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 14908019745, 18632700705, 23211909921, 0, 31014147105, 35342668833,
  40860275745, 43896951841, 0, 0, 15729124674, 18632700690, 23211909906, 0, 32273687874,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23245304100,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 28327481925, 31834968645, 36883862085, 40391348805, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 40853718375, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 40353534840, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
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

private def group5_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910157427223, group5_pathWords18, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group5_pathWords18.checked 17910157427223 = true from checked_of_cells (cells := group5_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  some w26, some w2, some w3421, none, some w3305, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w4850, some w846,
  some w650, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w18069, some w4986, some w15, some w258, some w1846, some w4352, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, some w29203, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w29202, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, none, some w2142, none, none, none, none, none, none, none, none, none,
  some w6055
]
private def group5_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 516504660325, 581592883525, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15727035410, 19451716370, 23211909906, 27188110098, 32369885490,
  35524289298, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789879655, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789879145, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842
]⟩

private def group5_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165684767, group5_pathWords19, 3, [0, 1, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords19.checked 17910165684767 = true from checked_of_cells (cells := group5_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w13, none, none,
  none, some w2, some w3421, none, some w3305, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w902, some w4157,
  some w80, some w15471, none, none, some w17, some w4986, some w15, some w258, some w917, some w4352, some w85, some w15470,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  none, none, some w24059, none, none, some w1537, none, none, none, none, none, none,
  some w24058, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords20 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885985, 35524289313,
  40926266145, 45474136865, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32369885970,
  35524289298, 40926266130, 45474136850, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 0, 0, 1989690145,
  0, 0, 2841985825, 0, 0, 0, 0, 0, 0,
  1989690130, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165684791, group5_pathWords20, 3, [0, 1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group5_pathWords20.checked 17910165684791 = true from checked_of_cells (cells := group5_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w30084, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, some w1039, some w3439, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, none, some w32435, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w32434, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, some w522, some w26344, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, some w5543, some w503, some w8584, some w7415, none, none, none, none,
  none, some w146, some w532, some w1819, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w23, some w882, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, none, none, some w11220, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14843
]
private def group5_pathWords21 : PathTable 10 := ⟨#[
  0, 160129522225, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 581592879700, 662249498500, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700387199335, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387198825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 17807411619, 22087690659, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390590070, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  0, 0, 2842133537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009831
]⟩

private def group5_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165684887, group5_pathWords21, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords21.checked 17910165684887 = true from checked_of_cells (cells := group5_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, some w100, some w3306, some w990, some w2466, some w32874, none, none,
  none, some w2, some w3421, none, some w3305, none, none, some w32873, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w32872, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, none, none, some w14, none, some w27261, none,
  none, some w141, none, none, none, none, some w15, none, some w27260, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w27259, none, none, some w29880, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4626, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11035, none, none,
  some w1702, none, some w4313, none, none, some w3053, none, none, none, none, some w2065, none,
  some w11111, none, none, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24057, none, none, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 444690813985, 516560626465, 581592896545, 662320940065,
  727586198305, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 727586198290, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 727586185525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 0, 0, 23211909921, 0, 31835050785, 0,
  0, 45507564321, 0, 0, 0, 0, 23211909906, 0, 31835050770,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31835038005, 0, 0, 45474136629, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612853041, 0, 0, 1418306337, 0, 2023117601,
  0, 0, 2844021537, 0, 0, 0, 0, 1418306322, 0,
  2023117586, 0, 0, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989689909, 0, 0, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165685015, group5_pathWords22, 2, [0, 1, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords22.checked 17910165685015 = true from checked_of_cells (cells := group5_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w2455, some w68,
  some w2226, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, none, some w319, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, some w582, some w503, some w4609, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w5850, some w4820, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w3165, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, none, none, some w11220, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 581592879685, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36349554980, 41390598020, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391913029, 43774277701, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  0, 0, 2842133537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165686807, group5_pathWords23, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords23.checked 17910165686807 = true from checked_of_cells (cells := group5_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w4150, some w4157,
  some w4615, some w1750, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, some w1749,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, some w165, none, none, none, none,
  none, some w87, some w2078, some w1188, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, some w3955, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10007, none, none, some w6429, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w9186
]
private def group5_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 31736824865, 35524289313,
  41396175905, 45504357153, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 45504357138, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32369742405, 36349555269, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 2017813281,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023109189, 0, 0, 2841842245, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844009319
]⟩

private def group5_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165688855, group5_pathWords24, 3, [0, 4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group5_pathWords24.checked 17910165688855 = true from checked_of_cells (cells := group5_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w599, some w4987, some w2440, some w245, some w27314, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w2536, some w258, some w27313, some w4352, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w1484, some w734, none, none, none, none, none, none,
  some w321, some w23, some w882, none, none, none, none, none, none, none, none, some w376,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w3509, none, some w2142, none, none, none, none, none, none, none, some w7772, none,
  some w24107, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group5_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15729124385, 19451716385, 23161578273, 27188110113, 32286286625, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23161578258, 27188110098, 32286286610,
  35524289298, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1416209185, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 0, 1416209170, 0,
  2017892914, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group5_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165692951, group5_pathWords25, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group5_pathWords25.checked 17910165692951 = true from checked_of_cells (cells := group5_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w19337, some w3300, some w3, some w3422, none, some w3306, some w499, none, some w4440, none, none,
  some w26, some w2, some w3421, some w636, some w3305, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, some w5073, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, some w19566, some w846,
  some w650, some w19855, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w19622, none, some w1017, none, none,
  none, none, none, none, none, none, some w1494, some w5101, none, none, none, none,
  none, none, none, none, none, some w19856, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6482, some w2080, some w6529, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2395, some w29870,
  none, none, none, none, none, none, none, none, none, some w19101, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, some w24607, some w12716, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24608, some w25626, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group5_pathWords26 : PathTable 10 := ⟨#[
  0, 169723992625, 251662788385, 298089816865, 363049100065, 0, 516560626465, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 363049100050, 434886056050, 516560626450, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  580378782115, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 516488931685, 581592883525, 662265169765, 700389431365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 568388628775, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389541225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36883804485, 41390602309, 45473739077, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 45473739080,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796415849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 2524066117, 2842108229, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2524066120,
  2842108232, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group5_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165750287, group5_pathWords26, 2, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords26.checked 17910165750287 = true from checked_of_cells (cells := group5_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w19337, some w1, some w3, some w3422, some w182, some w3306, some w2911, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w19855, none, none, none, none, none, none, some w5, none, some w1513, none,
  none, none, none, none, none, none, none, some w19622, none, some w157, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w19856, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, some w2743, some w26408, some w277, some w297, some w5824, some w16, some w6184, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, some w2080, some w29246, none, none, none, none, none, none,
  some w96, some w23, some w5571, some w3547, none, none, none, none, none, none, none, some w27573,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w19101, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, none, none, some w11179, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords27 : PathTable 10 := ⟨#[
  0, 169723992625, 251665994785, 298089816865, 363049100065, 434906896945, 516560626465, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700389431365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249636950, 0, 0, 0, 0,
  0, 0, 0, 0, 568388628775, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389541225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 18632700435, 22692655635, 27181681059,
  32369885715, 36276890019, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390602309, 43796305989, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391981654, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 35524289319, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796415849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 0, 0, 2735896645, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165750295, group5_pathWords27, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords27.checked 17910165750295 = true from checked_of_cells (cells := group5_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, some w107, none, some w1516, none, none,
  none, some w2, some w3421, none, some w3305, none, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w26409, none, some w5001, some w4157,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w3668, none, some w3174, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2981,
  none, some w2992, none, none, none, none, none, none, none, none, none, some w29872,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9984, none, some w2142, some w8409, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, some w10090, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w8420, none, some w10094, none, none, none, none, none, none,
  none, none, none, some w25628
]
private def group5_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 591152960545, 0,
  728069731105, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22692655905, 0, 31047701537, 35524289313,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36883862085, 0, 45473796677, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 0, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45473796680,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1452831521, 0, 2023117857,
  2220258081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 2842112581, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2305114679, 0, 2844008759,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842112584
]⟩

private def group5_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165815831, group5_pathWords28, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords28.checked 17910165815831 = true from checked_of_cells (cells := group5_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, some w84, some w3306, some w666, none, some w11, none, none,
  none, some w2, some w3421, some w83, some w3305, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w1544, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, none, none, some w3526, none, some w3157, some w4157,
  none, none, none, none, none, none, some w3525, none, some w3156, some w4352, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w1188, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w1702, none, some w8400, some w1296, none, none, none, none, none, none, some w2065, none,
  some w8399, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group5_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 434991899425, 516560626465, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 434991899410, 516560626450, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 0, 0, 22672941857, 0, 31229322017, 35524289313,
  0, 0, 0, 0, 0, 0, 22672941842, 0, 31229322002,
  35524289298, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1418306337, 0, 1955177249,
  2271847201, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  1955177234, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group5_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165946903, group5_pathWords29, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords29.checked 17910165946903 = true from checked_of_cells (cells := group5_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w4, some w30984, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25853, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, some w11367, some w503, some w584, some w326, none, none, none, none,
  none, some w87, some w532, some w1188, some w282, some w734, none, none, none, none, none, none,
  some w96, some w23, some w1623, none, none, none, none, none, none, none, none, some w115,
  some w35, some w4379, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w29137, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2142, none, none, some w11220, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 509393053765, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10810202673, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 32249648724, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390605398, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774395751, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774395753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117857,
  0, 0, 2842133537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910169879063, group5_pathWords30, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords30.checked 17910169879063 = true from checked_of_cells (cells := group5_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, some w38, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w27266, some w4157,
  some w79, some w29864, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, some w267, some w29863,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w882, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w24606, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17630, some w1194, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group5_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 31837094945, 35524289313,
  40926265905, 45471793953, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 41398265154, 45471793938, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2522120993, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2524459589, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group5_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910174073367, group5_pathWords31, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group5_pathWords31.checked 17910174073367 = true from checked_of_cells (cells := group5_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w11656, none, some w15597, none, none, some w11, none, none,
  some w26, some w468, some w11655, none, some w15596, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w5604, none,
  some w5614, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6442, some w2385, some w10144, some w2974, some w18567,
  some w79, some w41, none, none, some w17, some w3523, some w2384, some w9229, some w2973, some w18566, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w10133, some w986, some w10182, some w6474, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w2081, none, none, none, none, none, none, none, some w268,
  some w113, some w15383, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w10318, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group5_pathWords32 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 379946938945, 0, 516849021505, 0, 0,
  728121033265, 0, 0, 251665994770, 298624590610, 379946938690, 0, 516849021250, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938900, 0,
  516849021460, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18664036913, 23746683681, 27256304193, 32303063841, 35812684353,
  40926265905, 45507564577, 0, 0, 15729124674, 18664036914, 23746683666, 27256303938, 32303063826,
  35812684098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23746683668,
  27256304148, 32303063828, 35812684308, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 43789867126, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776313703, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776313193, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group5_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182461983, group5_pathWords32, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group5_pathWords32.checked 17910182461983 = true from checked_of_cells (cells := group5_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w469, none, some w30789, none, some w499, none, some w6223, none, none,
  some w26, some w468, none, some w30788, none, some w549, none, some w50, none, none, none, some w30180,
  none, some w4840, none, some w5073, none, some w56, none, none, none, none, some w5604, some w6549,
  some w5614, some w97, none, some w5102, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, some w6584, none, none,
  none, none, none, none, none, none, some w47, some w32867, none, none, none, none,
  none, none, none, none, none, some w5913, none, none, none, none, none, none,
  none, none, none, none, none, some w17996, some w3141, some w18106, some w2385, none, some w2974, none,
  some w1299, some w7994, none, none, some w25909, some w3523, some w2384, none, some w2973, none, some w124, some w88,
  none, none, none, some w18105, some w11289, none, some w1817, none, some w123, some w2682, none, none,
  none, none, some w26546, some w986, some w10182, some w6474, some w7938, some w5299, none, none, none, none,
  none, some w8502, some w1402, some w6482, none, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w18565,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w28411, some w29869,
  none, none, none, none, none, none, none, none, none, some w29134, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14619, none, some w9178,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w14750
]
private def group5_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298624590625, 0, 453708842305, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298624590610, 0, 453707585650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279835928995, 0, 442939836835, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 379946938900, 453707462740,
  516849021460, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637874535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727579825240, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637874025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10608876081, 15728994081, 18666123825, 23746683681, 0, 32303063841, 0,
  41391973697, 45505475121, 0, 0, 13226251890, 18664036914, 23746683666, 0, 32303063826,
  0, 40926265650, 45507564562, 0, 0, 0, 18666123795, 22567938467, 0,
  32369885475, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23780074260,
  27256304148, 32303063828, 35812684308, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 35812684071, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40385057880, 45473731672,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774346601, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2238128916, 0, 2842108692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735896152
]⟩

private def group5_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910182527503, group5_pathWords33, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords33.checked 17910182527503 = true from checked_of_cells (cells := group5_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w796, some w1, some w469, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w468, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w287, none,
  some w288, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w2617, some w810, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w528, none, none, none, none, none, none,
  none, none, none, none, none, some w25800, none, some w26263, some w2385, none, some w2974, none,
  none, none, none, none, none, some w26262, some w2384, none, some w2973, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4992, none, some w6467, none, none, none, none, none, none, none,
  none, none, some w532, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  some w1702, none, some w2142, none, none, none, none, none, none, some w2109, some w2065, none,
  some w24114, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group5_pathWords34 : PathTable 10 := ⟨#[
  0, 156102990385, 251665994785, 298624590625, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298624590610, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 379946938660, 0,
  516849021220, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249440615, 700386216295, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386215785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9803569713, 0, 19418161953, 23746683681, 0, 32303063841, 0,
  0, 0, 0, 0, 0, 19418161938, 23746683666, 0, 32303063826,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23746683684,
  0, 32303063844, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 1418306337, 0, 2023117857,
  0, 0, 0, 0, 0, 0, 1164550930, 1418306322, 0,
  2018941490, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group5_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910199239191, group5_pathWords34, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords34.checked 17910199239191 = true from checked_of_cells (cells := group5_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, none, some w11, none, none,
  some w26, some w2, some w285, none, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w15600, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w1249, some w1297, some w11418,
  some w79, some w41, none, none, some w1570, some w349, some w15, some w1035, some w1846, some w10220, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w1687, some w82, some w18478, some w1272, none, none, none, none, none, none,
  none, some w1816, some w1402, some w18573, none, none, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, some w4531, none,
  none, none, none, none, none, some w1918, none, none, some w3805, none, none, none,
  none, none, none, some w4324, none, none, none, none, none, none, none, none,
  none, some w4321
]
private def group5_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517168374085, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27793175105, 32369885745, 36349555265,
  40926265905, 45507564577, 0, 0, 15729054738, 18631729938, 23211909906, 27793174850, 32369885490,
  36349555010, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772308,
  27793175060, 32323023380, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 28078973253, 31837069637, 36132036933, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 982930465, 0, 0, 0, 0,
  0, 0, 2844152865, 0, 0, 982930450, 0, 0, 0,
  0, 0, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2841985555
]⟩

private def group5_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216016415, group5_pathWords35, 3, [0, 1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords35.checked 17910216016415 = true from checked_of_cells (cells := group5_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w31061, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w3155, some w4343, some w27634,
  some w79, some w141, none, none, some w17, some w349, some w15, some w373, some w27329, some w2756, none, some w142,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w1792, some w503, some w162, some w2174, none, none, none, none,
  none, some w671, some w532, some w4587, none, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w4313, none, none, some w3650, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517168387105, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 28078986273, 31837082657, 36132049953,
  40926265905, 45507564321, 0, 0, 15729124674, 18631729938, 23211909906, 27793175874, 32323024194,
  36349556034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32369881380, 36349554980, 40926261540, 45506441508, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2023117601,
  0, 0, 2844152609, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216016663, group5_pathWords36, 3, [0, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords36.checked 17910216016663 = true from checked_of_cells (cells := group5_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w15600, some w846,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, some w1067,
  none, none, none, none, some w1570, some w349, some w15, none, some w1846, some w1273, some w124, some w88,
  none, none, none, some w1173, some w8476, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w18478, some w1272, none, some w1451, none, none, none, none,
  none, some w1816, some w1402, some w18573, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, some w2452, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14602, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group5_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517168374085, 581592883525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 15729054738, 18631729938, 23211909906, 0, 32369885490,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567881123, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 32323023380, 36349555220, 0, 45507552020, 0, 0, 0, 0,
  0, 28078973253, 31837069637, 36132036933, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023104837, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group5_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216018447, group5_pathWords37, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords37.checked 17910216018447 = true from checked_of_cells (cells := group5_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30297, some w182, some w5065, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w3869, some w97, some w3568, some w2007, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, some w2743, some w26375, some w277, some w297, some w5824, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, some w343, some w7416, none, none, none, none,
  none, some w671, some w532, some w4587, some w7402, some w5858, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w1640, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586
]
private def group5_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361440385585, 434906896945, 490790754865, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  489956148820, 591146415700, 662249637460, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18632700435, 22590024099, 27181681059,
  32369885715, 36276890019, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 41390601812, 43774346836, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 41390602341, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1451860769, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700
]⟩

private def group5_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216081943, group5_pathWords38, 3, [0, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords38.checked 17910216081943 = true from checked_of_cells (cells := group5_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w4196, some w107, some w4037, some w1802, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w3739, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, some w247, some w3331, none, none,
  none, none, none, none, none, none, some w8, some w1533, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3268, some w489, some w2208, some w14, none, some w5001, none,
  some w418, some w41, none, none, some w17, some w2246, some w15, none, some w7335, some w246, some w6503, some w6176,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w3527, some w22, some w3665, some w503, none, some w5595, none, none, none, none,
  none, some w3832, some w532, some w3668, some w5026, some w3174, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2981,
  some w3675, some w2992, none, none, none, none, none, none, none, none, some w348, some w4829,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24605, some w8455, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group5_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 496765391905, 591152960545, 662356513825,
  702102787105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 728105161285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728103133495, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548302200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754478385, 15729054753, 18632700705, 23211909921, 0, 31047701537, 0,
  41397146657, 45507564577, 0, 0, 15729124674, 18632700690, 23211909906, 0, 31047836994,
  36947060034, 41397282114, 43881424194, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23245304100,
  27793174820, 32323023140, 36349554980, 0, 45506572580, 0, 0, 0, 0,
  0, 28327481925, 31837065797, 36883862085, 40910393925, 45473796677, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36881834295, 40908366135, 45471768887, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45471769464,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2522095927, 2841985591,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group5_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910216147479, group5_pathWords39, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords39.checked 17910216147479 = true from checked_of_cells (cells := group5_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w349, some w15, none, none, none, none, none,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, some w584, some w326, none, none, none, none,
  none, some w671, some w532, some w4587, some w282, none, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w1640, none, some w7786, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, some w2428, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group5_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1451860769, 0, 2020188961,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 1989816612, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group5_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910220210711, group5_pathWords40, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group5_pathWords40.checked 17910220210711 = true from checked_of_cells (cells := group5_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w646, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w1297, some w2809,
  some w2604, some w283, none, none, some w17, some w349, some w15, none, some w4152, none, some w267, none,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, some w2902, none, none, none, none,
  none, some w671, some w2497, some w4587, some w2503, some w29881, none, none, none, none, none, none,
  some w96, some w23, none, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w348, some w2257,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7786, none, some w193, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2113, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group5_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 516379005985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 32369885745, 35342668833,
  41398195233, 43896951841, 0, 0, 15729124674, 18631729938, 23211909906, 0, 32273687874,
  0, 41398265154, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 45474132260, 0, 0, 0, 0,
  0, 28078969413, 31834968645, 36132033093, 40391348805, 45474845253, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2020188961,
  0, 2557891617, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553431399, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group5_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910224405015, group5_pathWords41, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group5_pathWords41.checked 17910224405015 = true from checked_of_cells (cells := group5_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w489, some w4987, some w26401, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w26400, some w258, some w6917, some w4352, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, some w7786, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540
]
private def group5_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15729054753, 19451716385, 22689719073, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 22689719058, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 2020188961,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901
]⟩

private def group5_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910232793623, group5_pathWords42, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords42.checked 17910232793623 = true from checked_of_cells (cells := group5_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w1472, none, some w13, none, none,
  some w26, some w2, some w824, none, none, some w453, none, some w12, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, some w3008, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, none, some w902, none,
  some w80, some w449, none, none, some w950, some w51, some w15, some w1845, some w917, some w15187, some w85, some w88,
  none, none, none, some w134, some w6898, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w1272, none, some w474, none, none, none, none,
  none, some w992, some w1402, some w7365, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w9384, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17328, none,
  none, some w1021, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w4550, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 0, 581519358610,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 701172909925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 0, 32369885985, 0,
  40926266145, 45507564593, 0, 0, 13226113170, 18630613554, 23211909906, 27793175570, 32369885970,
  36349555730, 40926266130, 45507564562, 0, 0, 0, 18630611475, 23211876675, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43823306870, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1452946450, 0,
  0, 2271560466, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2737407845, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778479, group5_pathWords43, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group5_pathWords43.checked 17910685778479 = true from checked_of_cells (cells := group5_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1472, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w1804, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w1596, some w2072, some w291, some w14, some w448, some w902, some w4355,
  some w80, some w41, none, none, some w17, some w51, some w15, none, some w917, some w2977, some w85, some w204,
  none, none, none, some w134, none, none, some w297, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w2549, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  none, none, none, none, none, some w1537, none, none, none, some w2109, none, none,
  none, none, none, some w4322, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14755
]
private def group5_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581519517985, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726406551160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11147826225, 14049315105, 18630611505, 23211909921, 27793175585, 32369885985, 36349555745,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32369885970,
  36344969874, 40926266130, 45507564594, 0, 0, 0, 18630611475, 0, 0,
  32369885715, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45400409447, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 0, 0, 0,
  0, 0, 2841985825, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985810, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2735904340
]⟩

private def group5_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778487, group5_pathWords44, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords44.checked 17910685778487 = true from checked_of_cells (cells := group5_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, some w5898, none, some w4209, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w51, some w15, none, some w1846, some w2753, some w124, some w88,
  none, none, none, some w134, none, none, some w1817, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w12919, some w1272, none, some w474, none, none, none, none,
  none, some w400, some w1402, some w5015, none, some w588, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w2243, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17520, none, some w3521,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group5_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 581592883540, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 0, 32369885490,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  32369885475, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31837069652, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175061, 31837069637, 36349555221, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271814420, 0, 2844222740, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group5_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778511, group5_pathWords45, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords45.checked 17910685778511 = true from checked_of_cells (cells := group5_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, some w148, none, some w11, none, none,
  none, some w2, none, some w661, none, some w6561, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, some w3433, none, some w667, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w3444,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w13446, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w291, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w10179, some w2753, none, some w1132,
  none, none, none, some w134, none, some w3528, some w297, some w12993, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w8515, some w503, some w1225, some w1131, none, none, none, none,
  none, some w400, some w532, some w5015, none, some w588, none, none, none, none, none, none,
  some w479, some w23, none, none, none, none, none, none, none, none, none, some w662,
  some w35, some w15386, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5215, none, some w8454,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group5_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 581592880450,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 581516372260, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700436355190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700436354680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630611505, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31837066562,
  36344773266, 0, 45507563826, 0, 0, 0, 18630611475, 0, 27792655635,
  32369885715, 36349035795, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32369873700, 36349554980, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 31837065797, 36349555221, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 43777272167, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271548196, 0, 2841973540, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group5_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778519, group5_pathWords46, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group5_pathWords46.checked 17910685778519 = true from checked_of_cells (cells := group5_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, some w464, none, none,
  some w26, some w2, none, some w600, none, some w6205, none, some w50, none, none, none, some w476,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w109,
  none, some w3434, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w4208,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, none, some w10180, some w2754,
  none, some w1037, none, none, some w950, some w51, some w15, none, some w1846, none, some w124, some w88,
  none, none, none, some w134, none, some w3976, some w1817, some w27790, some w123, some w176, none, none,
  none, none, some w787, some w82, some w8516, some w1272, some w1116, some w920, none, none, none, none,
  none, some w146, some w1402, some w1819, none, some w588, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w838, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3379, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group5_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581517812500, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700420626550, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 0, 31837070657, 36344863281,
  0, 45507564081, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792659475,
  32369885475, 36349039635, 40926265635, 45507564051, 0, 0, 0, 0, 23211877140,
  27793175060, 32369877780, 36349555220, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837069637, 36349554981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group5_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778575, group5_pathWords47, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords47.checked 17910685778575 = true from checked_of_cells (cells := group5_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, some w477, none, some w7467, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w2183, none, some w397, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3886,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w3153, none, some w1421,
  none, some w141, none, none, some w950, some w51, some w15, none, some w12920, none, some w124, some w142,
  none, none, none, some w134, none, some w3152, some w1817, some w18626, some w123, some w93, none, none,
  none, none, some w787, some w82, some w7891, some w1272, some w684, some w1276, none, none, none, none,
  none, some w992, some w1402, some w7365, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w1485,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w14828,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5790
]
private def group5_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 581592896530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581518922260, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 701490174070, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792651585, 0, 36344932641,
  0, 45507564321, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31837082642,
  0, 40926265650, 45507564306, 0, 0, 0, 18630611475, 0, 27792643155,
  32369885475, 36349023315, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32369881620, 36349555220, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2841981460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837665400
]⟩

private def group5_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685778703, group5_pathWords48, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords48.checked 17910685778703 = true from checked_of_cells (cells := group5_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w422, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w2926, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w3063, none,
  none, none, none, none, some w950, some w51, some w15, none, some w1846, some w607, some w124, some w88,
  none, none, none, some w134, some w2882, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1643, some w1272, none, some w546, none, none, none, none,
  none, some w992, some w7354, some w7365, some w564, some w1274, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, some w2243, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w2961
]
private def group5_pathWords49 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517983327250, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 701778438535, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32365569345, 0,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32369885490,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077155, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365426260, 36349555220, 0, 45507555860, 0, 0, 0, 0,
  0, 27792650565, 32369746245, 36349030725, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 2271847186, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837526136
]⟩

private def group5_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685782543, group5_pathWords49, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group5_pathWords49.checked 17910685782543 = true from checked_of_cells (cells := group5_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w15714, none, none, none, none,
  none, some w859, none, some w15620, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w3564, none, some w789,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w15759, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5234, some w291, some w14, none, some w1297, none,
  some w79, some w41, none, none, some w17, some w12787, some w15, none, some w18402, none, some w1694, none,
  none, none, none, some w134, some w18171, some w5532, some w297, some w4594, some w16, some w4827, none, none,
  none, none, some w18213, some w22, some w18399, some w503, some w928, some w4014, none, none, none, none,
  none, some w18378, some w532, some w18697, none, some w19268, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w18694,
  some w35, some w19265, none, none, none, none, none, none, none, none, some w18833, some w19264,
  none, none, none, none, none, none, none, none, none, some w4012, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2658, none, some w10061, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group5_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 700474549570, 0, 0, 0, 0, 0, 434900535715, 0,
  580127123875, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 580150436950, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727548309880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722632817, 18630611505, 23211909921, 0, 32369885745, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18632700210, 23211909906, 0, 30394639682,
  0, 41390925122, 0, 0, 0, 0, 18630611475, 22583667107, 27181811475,
  32369885715, 36813760275, 40926265875, 45403694867, 0, 0, 0, 0, 23245296420,
  27793174820, 30370600532, 36349554980, 41391584852, 45402388052, 0, 0, 0, 0,
  0, 28327359045, 31837065797, 36883739205, 0, 45473673797, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36881834775, 41390589287, 45471769367, 0,
  0, 0, 0, 0, 0, 0, 0, 40353542520, 45471768952,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511337, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2266178646, 0, 2735904886, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group5_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685811223, group5_pathWords50, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords50.checked 17910685811223 = true from checked_of_cells (cells := group5_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w4137, some w14, none, some w11342, none,
  some w1299, none, none, none, some w9199, some w51, some w15, none, some w1846, none, some w124, some w88,
  none, none, none, some w2743, some w11289, none, some w1817, some w5018, some w123, some w5590, none, none,
  none, none, some w8479, some w82, some w4580, some w1272, some w343, some w474, none, none, none, none,
  none, some w8502, some w1402, some w6482, none, some w6529, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10227,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w9336, some w5593,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords51 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18632700465, 23211909921, 0, 30663075137, 0,
  41391973697, 0, 0, 0, 13226121330, 18630613554, 23211909906, 0, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 18632700435, 22567938467, 0,
  32369885475, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23245300500,
  27793175060, 30622258772, 36349555220, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910685843983, group5_pathWords51, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group5_pathWords51.checked 17910685843983 = true from checked_of_cells (cells := group5_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w666, none, some w464, none, none,
  some w26, some w2, none, some w83, none, some w665, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, some w9497, none, none, none, none, none, none, some w34, none, none, some w1254,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w8082, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w3526, some w3149, some w3157, some w15164,
  none, none, none, none, some w950, some w51, some w3525, some w692, some w3156, some w6927, some w124, some w88,
  none, none, none, some w134, some w26505, some w1311, some w1817, some w8529, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w1272, none, some w474, none, none, none, none,
  none, some w992, some w1402, some w7365, some w1948, some w11566, none, none, none, none, none, none,
  some w1022, some w90, none, some w2082, none, none, none, none, none, none, none, some w904,
  some w113, some w10317, none, none, none, none, none, none, none, none, some w1002, some w13183,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5789
]
private def group5_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638005605, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700391511160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 22672941857, 27186991665, 31229322017, 36311568945,
  0, 0, 0, 0, 13226113170, 18630613554, 22672941842, 27186993714, 31229322002,
  36311570994, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23245308195, 27186991635,
  32369885475, 36311568915, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 41391572837, 43774469957, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798525014, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 43774469447, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43798385784,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2837648504
]⟩

private def group5_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910686040591, group5_pathWords52, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group5_pathWords52.checked 17910686040591 = true from checked_of_cells (cells := group5_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w11638, none, some w11690, some w453, none, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w15591, none, some w598, some w2368, none, none, none, none, none, some w31, none, some w846,
  none, some w32554, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w3095, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, none, none, none, some w950, some w14902, some w15, some w1618, some w1846, some w11396, some w124, some w88,
  none, none, none, some w134, some w26366, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w18462, some w1272, some w3997, some w29270, none, none, none, none,
  none, some w992, some w1402, some w7365, some w1057, some w5047, none, none, none, none, none, none,
  some w1022, some w90, none, some w5291, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w29269,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w6055, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361187678770, 0, 515737295410, 581519358610,
  0, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515701904980, 0, 662265427540, 726438278740, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700774318405, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700776007015, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 17590295090, 23211909906, 27180702258, 32369885490,
  34700958258, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22574229795, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32232347220, 36349555220, 39243511380, 43798394900, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 41391589221, 45402392421, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43798500438, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43798385688,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2023117842, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910687875599, group5_pathWords53, 3, [1, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group5_pathWords53.checked 17910687875599 = true from checked_of_cells (cells := group5_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, none, none, some w7460, some w453, some w354, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w907, none, none, none, none, none, some w31, none, some w846,
  none, some w7511, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w27305, none,
  some w2893, none, none, none, some w950, some w51, some w15, none, some w1846, some w7362, some w124, some w771,
  none, none, none, some w134, some w26360, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w11368, some w1272, some w1849, some w7989, none, none, none, none,
  none, some w992, some w7349, some w7365, some w7391, some w10354, none, none, none, none, none, none,
  some w1022, some w90, none, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w13231,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, some w398, some w9179, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17625, some w25617, none, none, none, none, none, none, none, none,
  none, some w5786
]
private def group5_pathWords54 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 0, 0, 516379005970, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 726406821460, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586120005, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 32265299265, 0,
  39250781505, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32369885490,
  35342668818, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22568068995, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32263804500, 36349555220, 39212054100, 45474132500, 0, 0, 0, 0,
  0, 27792650565, 31834972485, 36349030725, 40391352645, 45474132293, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45471765048,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 2557891602, 2842133266, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2522092088,
  2841985336, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866665
]⟩

private def group5_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910694167055, group5_pathWords54, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords54.checked 17910694167055 = true from checked_of_cells (cells := group5_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w3422, none, some w3306, none, none, some w464, none, none,
  some w26, some w2, some w3421, none, some w3305, some w453, none, some w50, none, none, none, none,
  some w2687, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, some w19566, some w846,
  some w650, some w19860, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1679, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w15, none, some w1846, some w4352, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1402, some w7365, none, some w19104, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w19071,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  some w6055, some w2243, none, some w25635, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24054, some w1686, none, some w11183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w25141
]
private def group5_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 363049100050, 0, 516560626450, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 371384723875, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 516488931685, 581592883525, 662265169765, 700391520325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 32369885490,
  35524289298, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837069637, 36349030725, 0, 43798394949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774469448,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  2023117842, 2271847186, 0, 2842133522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989292357, 2309169477, 0, 2735904837, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737399112
]⟩

private def group5_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910702555663, group5_pathWords55, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords55.checked 17910702555663 = true from checked_of_cells (cells := group5_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, some w148, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w135, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w19860, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w1679, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, some w134, some w26403, none, some w297, some w324, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, some w1484, some w19104, none, none, none, none, none, none,
  some w96, some w23, some w882, some w3412, none, none, none, none, none, none, none, some w115,
  some w35, some w4823, none, none, none, none, none, none, none, none, some w140, some w19071,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, none, some w11220, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11183
]
private def group5_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700391520325, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700391638375, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 18630611475, 22690566675, 0,
  32369885715, 36344965539, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391785829, 43798394949, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 43774477398, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43798512999, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774469448,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 0, 2842133537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735904837
]⟩

private def group5_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910702555671, group5_pathWords56, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords56.checked 17910702555671 = true from checked_of_cells (cells := group5_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, none, none, some w117, none, none,
  some w26, some w2, some w285, none, none, none, none, some w579, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1249, some w1297, some w11418,
  some w79, some w41, none, none, some w613, some w121, some w15, some w1035, some w1846, some w10220, some w124, some w88,
  none, none, none, none, none, none, some w297, none, some w16, some w93, none, none,
  none, none, some w656, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w773, some w1402, some w11417, none, none, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, some w4531, none,
  none, none, none, none, none, some w5788, none, none, some w3805, none, none, none,
  none, none, none, some w9165, none, none, none, none, none, none, none, none,
  none, some w4321
]
private def group5_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 0, 0,
  702637560865, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 0,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27793175105, 32369885745, 36349555265,
  40926265905, 45507564577, 0, 0, 15442793490, 18630611730, 23211909906, 27793174850, 32369885490,
  36349555010, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27792712005, 31837069637, 36349092165, 0, 0, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 982930465, 0, 0, 0, 0,
  0, 0, 2744538145, 0, 0, 982930450, 0, 0, 0,
  0, 0, 0, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2841985555
]⟩

private def group5_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222649375, group5_pathWords57, 3, [0, 1, 2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group5_pathWords57.checked 17911222649375 = true from checked_of_cells (cells := group5_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, none, none, none,
  some w26, some w2, none, some w600, none, some w6205, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w1039, none, some w3888, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w10180, some w27792,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1846, some w27791, some w124, some w88,
  none, none, none, some w4984, none, none, some w1817, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w8516, some w1272, some w1116, some w920, none, none, none, none,
  none, some w146, some w1402, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w2243, none, some w9165, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14639, none, some w25228,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group5_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581592880210,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581592879700, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 31837070657, 36349093185,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32369885490,
  36349088850, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  32369885475, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32369877780, 36349555220, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837069637, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818260, 0, 2744537620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group5_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222649487, group5_pathWords58, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group5_pathWords58.checked 17911222649487 = true from checked_of_cells (cells := group5_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w579, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w4210, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w130, some w116, some w14, none, some w5546, some w1067,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w1846, some w1273, some w124, some w88,
  none, none, none, some w1173, some w3824, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w656, some w82, some w1481, some w1272, none, some w6522, none, none, none, none,
  none, some w773, some w1402, some w11417, some w1288, some w1359, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, some w1840, none,
  none, none, none, some w9165, none, none, none, none, some w17291, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25227
]
private def group5_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 702637560850, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 702637547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 15729124673, 18630611745, 23211909921, 0, 32366552385, 36946732353,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32369885490,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567876755, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 32366470740, 36349555220, 0, 43914846740, 0, 0, 0, 0,
  0, 27792712005, 31837069637, 36349092165, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 1450742546, 0,
  0, 0, 0, 2744538130, 0, 0, 0, 0, 1410492835,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2744525125
]⟩

private def group5_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222651407, group5_pathWords59, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group5_pathWords59.checked 17911222651407 = true from checked_of_cells (cells := group5_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w579, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w3573,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w32617, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, none, some w116, none, none, none, some w4160,
  none, some w4828, none, none, none, some w121, none, none, none, some w6135, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1272, none, some w1526, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11036, none, some w955,
  none, none, none, some w1296, none, some w9158, none, none, none, some w2109, none, none,
  none, some w2243, none, some w9165, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14639, none, some w25230,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group5_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 702637560850, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 702637282390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 702601761400, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 0, 18630611745, 0, 0, 0, 36828570945,
  0, 45418505537, 0, 0, 0, 18630611730, 0, 0, 0,
  36827321970, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349555220, 0, 45417133652, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663315777, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2737268033, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818260, 0, 2744545812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group5_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222714895, group5_pathWords60, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords60.checked 17911222714895 = true from checked_of_cells (cells := group5_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w2911, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w1969, some w1297, some w27655,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, some w2743, none, some w277, some w297, some w5824, some w16, some w92, none, none,
  none, none, some w156, some w22, some w4580, some w503, some w343, some w1526, none, none, none, none,
  none, some w191, some w532, some w2337, none, some w5858, none, none, none, none, none, none,
  some w222, some w23, none, some w1949, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w29386,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w8414, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group5_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 580430240305, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181680945, 32369885745, 36276889905,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 18632700435, 0, 27181681059,
  32369885715, 36276890019, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 30622258772, 36349554980, 41390601812, 45417133652, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 43914830934, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43912610424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271818020, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group5_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911222714903, group5_pathWords61, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group5_pathWords61.checked 17911222714903 = true from checked_of_cells (cells := group5_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, none, some w2308, none, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w1607, none, some w62, some w659, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, some w483, some w1297, some w5823,
  some w79, some w41, none, none, some w17, some w121, some w15, none, none, none, none, some w456,
  none, none, none, none, some w3970, none, some w297, none, some w16, some w92, none, none,
  none, none, some w156, some w22, some w15092, some w503, some w1345, some w326, none, none, none, none,
  none, some w191, some w532, some w2337, some w282, some w29388, none, none, none, none, none, none,
  some w222, some w23, none, none, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, some w2142, none, none, some w5788, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, none, none, some w25231,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group5_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 0, 516005730865, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  515953563220, 0, 662249698900, 726674208340, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 27181750833, 32369885745, 34969393713,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  0, 0, 43914847554, 0, 0, 0, 0, 22591007139, 0,
  32369885715, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 32247092820, 36349554980, 39479440980, 43774408276, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 41390606181, 43912757829, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 2023117857,
  0, 0, 2744538145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 0, 0, 2744547364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group5_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911226843671, group5_pathWords62, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group5_pathWords62.checked 17911226843671 = true from checked_of_cells (cells := group5_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group5_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w117, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w1425, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w26405, some w245, some w27311, some w4157,
  some w79, some w41, none, none, some w17, some w121, some w26404, some w258, some w27310, some w4352, none, some w456,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w156, some w22, none, some w503, none, none, none, none, none, none,
  none, some w191, some w532, some w2337, some w3065, some w734, none, none, none, none, none, none,
  some w222, some w23, some w882, some w4181, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631, some w9142, some w25232, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group5_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  702637560865, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 726673950565, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 22690566945, 27188110113, 32285037345, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 18630611730, 22690566930, 27188110098, 32285037330,
  35524289298, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 31837065797, 36349088325, 39479183205, 43774150501, 0, 0, 0,
  0, 0, 0, 32366470230, 36946650198, 41390590070, 45417121910, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 2468644709, 2744547397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group5_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911239426583, group5_pathWords63, 3, [4, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group5_pathWords63.checked 17911239426583 = true from checked_of_cells (cells := group5_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch20 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group5_seed0, group5_seed1, group5_seed2, group5_seed3, group5_seed4, group5_seed5, group5_seed6, group5_seed7, group5_seed8, group5_seed9, group5_seed10, group5_seed11, group5_seed12, group5_seed13, group5_seed14, group5_seed15, group5_seed16, group5_seed17, group5_seed18, group5_seed19, group5_seed20, group5_seed21, group5_seed22, group5_seed23, group5_seed24, group5_seed25, group5_seed26, group5_seed27, group5_seed28, group5_seed29, group5_seed30, group5_seed31, group5_seed32, group5_seed33, group5_seed34, group5_seed35, group5_seed36, group5_seed37, group5_seed38, group5_seed39, group5_seed40, group5_seed41, group5_seed42, group5_seed43, group5_seed44, group5_seed45, group5_seed46, group5_seed47, group5_seed48, group5_seed49, group5_seed50, group5_seed51, group5_seed52, group5_seed53, group5_seed54, group5_seed55, group5_seed56, group5_seed57, group5_seed58, group5_seed59, group5_seed60, group5_seed61, group5_seed62, group5_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group6_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w579, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w1309, some w691, some w116, some w14, none, none, none,
  none, some w2765, none, none, some w613, some w121, some w15, none, some w1846, some w4158, some w124, some w88,
  none, none, none, some w134, none, none, some w1817, some w2976, some w123, some w93, none, none,
  none, none, some w656, some w82, none, some w1272, none, some w474, none, none, none, none,
  none, some w773, some w1402, some w11417, none, some w588, none, none, none, none, none, none,
  some w832, some w90, none, none, none, none, none, none, none, none, none, some w870,
  some w113, some w795, none, none, none, none, none, none, none, none, some w972, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  none, some w2243, none, some w9165, none, none, none, none, none, none, none, some w1295,
  none, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords0 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 702637560850, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9555109185, 13581641025, 18630611745, 23211909921, 0, 0, 0,
  0, 43914847553, 0, 0, 15442793490, 18630611730, 23211909906, 0, 32369885490,
  36344959890, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  32369885475, 36344959635, 40926265635, 45507564563, 0, 0, 0, 0, 23211880980,
  27793175060, 0, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27792712005, 31837069637, 36349092165, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32366531670, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36828169575, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  0, 2271847186, 0, 2744538130, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17911759520271, group6_pathWords0, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords0.checked 17911759520271 = true from checked_of_cells (cells := group6_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w70, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w320, some w1818,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w328, some w903, some w124, some w88,
  none, none, none, none, some w280, none, some w297, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, some w3172, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w3548, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4536, none,
  none, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17778
]
private def group6_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 31764095777, 36344994353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 43776575333, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43776305543, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450742802, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867685
]⟩

private def group6_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296391199, group6_pathWords1, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords1.checked 17912296391199 = true from checked_of_cells (cells := group6_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w70, none, some w5915, none, none,
  some w26, some w2, none, some w600, none, some w69, none, some w50, none, none, none, some w476,
  none, none, none, some w5076, none, some w56, none, none, none, none, some w27, some w109,
  none, some w1039, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, some w2848,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w4212, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w18029, some w51, none, none, none, some w903, none, some w88,
  none, none, none, some w3651, none, none, none, some w18628, none, some w176, none, none,
  none, none, none, none, none, some w1272, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7427,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, some w2109, none, none,
  none, some w2243, none, some w3649, none, none, none, some w12476, none, none, none, some w1295,
  none, some w7828, none, none, none, none, none, none, none, some w3379, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group6_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581519909665, 0,
  700707211585, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  581517265315, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581592879700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726943291000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 13230437970, 18630613554, 0, 0, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 19737760275, 0, 0,
  0, 36349170195, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 36349555220, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45433902712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 1164550930, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 1233610019, 0,
  0, 0, 2271559971, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 2271552276, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group6_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296391311, group6_pathWords2, 2, [1, 2, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group6_pathWords2.checked 17912296391311 = true from checked_of_cells (cells := group6_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w1039, none, some w4432, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, some w2848,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w32437, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w4988, some w14, some w5536, some w320, some w27793,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w3651, some w280, some w4778, some w297, some w18628, some w16, some w176, none, none,
  none, none, some w73, some w22, some w5543, some w503, none, some w7421, none, none, none, none,
  none, some w146, some w532, some w1819, none, some w1168, none, none, none, none, none, none,
  some w159, some w23, none, some w918, none, none, none, none, none, none, none, some w200,
  some w35, some w29113, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, some w1198,
  none, none, none, none, none, none, none, some w8415, none, some w25034, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group6_pathWords3 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 581592879700, 0, 700387326100, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700387203190, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700387202680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 19737760305, 23211909921, 27792790065, 31764095777, 36349170225,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 19737760275, 23211885075, 27792790035,
  32369885715, 36349170195, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31837065812, 36349554980, 0, 43794200724, 0, 0, 0, 0,
  0, 27793174821, 31837065797, 36349554981, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774200167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 2844222756, 0, 0, 0,
  0, 0, 0, 0, 2271847205, 0, 2735884645, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group6_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296391319, group6_pathWords3, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords3.checked 17912296391319 = true from checked_of_cells (cells := group6_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w69, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, some w2309, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, none, some w4137, none, none, none, some w5272,
  none, some w7988, none, none, none, some w51, none, none, none, some w903, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1272, none, some w4619, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5593,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11036, none, some w955,
  none, none, none, some w1296, none, some w5791, none, none, none, some w2109, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11129, none, some w9178,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6425
]
private def group6_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 580378072150, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 0, 18632700465, 0, 0, 0, 36848431665,
  0, 45438366257, 0, 0, 0, 18630613554, 0, 0, 0,
  36344994354, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36349555220, 0, 43796436564, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663315777, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2839897889, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2305237780, 0, 2842108692, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2839622264
]⟩

private def group6_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296456719, group6_pathWords4, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group6_pathWords4.checked 17912296456719 = true from checked_of_cells (cells := group6_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w4137, some w14, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, some w2743, some w280, some w3656, some w297, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, some w4580, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w29132, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14564, none, some w631, none, some w25122, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group6_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18632700465, 23211909921, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 18632700435, 23211885075, 27189080595,
  32369885715, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 30622258772, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774339397, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1772294725, 0, 2309165637, 0, 2737269061, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group6_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912296456727, group6_pathWords5, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords5.checked 17912296456727 = true from checked_of_cells (cells := group6_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1228, none, some w3306, some w70, none, some w11, none, none,
  none, some w2, some w1227, none, some w3305, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, none, none, some w14, none, some w320, some w4157,
  none, none, none, none, none, none, some w15, none, some w328, some w4352, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w532, some w1188, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, none,
  some w1702, none, some w11108, some w1296, none, none, none, none, none, none, some w2065, none,
  some w9999, some w2243, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17500
]
private def group6_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371385279265, 0, 516560626465, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 371385279250, 0, 516560626450, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 0, 0, 23211909921, 0, 31764095777, 35524289313,
  0, 0, 0, 0, 0, 0, 23211909906, 0, 31764095762,
  35524289298, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 0, 1418306337, 0, 2018091809,
  2271847201, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  2018091794, 2271847186, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216929639
]⟩

private def group6_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912313168407, group6_pathWords6, 2, [0, 1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group6_pathWords6.checked 17912313168407 = true from checked_of_cells (cells := group6_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2038, some w70, none, some w11, none, none,
  none, some w2, none, none, some w2037, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w2087, some w68,
  none, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, some w489, some w342, some w14, none, some w320, some w2892,
  some w79, some w41, none, none, some w17, some w349, some w15, none, some w328, some w2975, none, none,
  none, none, none, none, some w280, none, some w297, none, some w16, some w392, none, none,
  none, none, some w510, some w22, some w3665, some w503, none, none, none, none, none, none,
  none, some w671, some w532, some w4587, none, some w1168, none, none, none, none, none, none,
  some w96, some w23, none, some w918, none, none, none, none, none, none, none, some w115,
  some w35, some w5286, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4540, none, none, some w17787, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517095400225, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517095400210, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517168370245, 581592879685, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 15729054753, 18631729953, 23211909921, 0, 31764095777, 36059063073,
  40926265905, 45507564577, 0, 0, 15729124674, 18631729938, 23211909906, 0, 31764095762,
  36059063058, 0, 0, 0, 0, 0, 0, 23211885075, 0,
  32369885715, 0, 40926265875, 45506445843, 0, 0, 0, 0, 23229772068,
  27793174820, 32323023140, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 31837065797, 36132033093, 0, 43793352549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774154855, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1989816901, 0, 0, 2737084517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912363500055, group6_pathWords7, 3, [4, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords7.checked 17912363500055 = true from checked_of_cells (cells := group6_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w70, none, some w464, none, none,
  some w26, some w2, none, none, none, some w69, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, some w825, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, some w320, some w2541,
  none, none, none, none, some w950, some w51, some w15, none, some w328, some w903, some w124, some w88,
  none, none, none, some w134, some w3146, none, some w1817, some w1574, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w1272, none, some w474, none, none, none, none,
  none, some w992, some w1402, some w7365, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w1770, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w3805, none, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, some w1295,
  none, some w7828, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 581519909665, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 700638136165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 31764095777, 36344992305,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211884835, 0,
  32369885475, 36344992275, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 982930450, 0, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2841985315, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17912833262095, group6_pathWords8, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group6_pathWords8.checked 17912833262095 = true from checked_of_cells (cells := group6_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w4855, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w4854, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, some w689, none, none, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13450, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w93, none, none,
  none, none, some w201, some w82, some w1332, some w1272, none, none, none, none, none, none,
  none, some w239, some w1402, some w2978, none, none, none, none, none, none, none, none,
  some w232, some w90, none, some w4380, none, none, none, none, none, none, none, some w268,
  some w113, some w13174, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581525189185, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581525188930,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637877880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36349555220, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43789867367, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443874847, group6_pathWords9, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords9.checked 17914443874847 = true from checked_of_cells (cells := group6_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, none, some w1392, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1025, some w902, some w10219,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1043, some w917, some w10218, some w85, some w204,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  some w12504, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586, none, none, some w4972, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group6_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 0, 581525189665, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851745, 32369885985, 36349231905,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27792851730, 32369885970,
  36349231890, 40926266130, 45507564594, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 1452946465, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700, 0, 0, 2271847204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group6_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443874871, group6_pathWords10, 3, [0, 3, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords10.checked 17914443874871 = true from checked_of_cells (cells := group6_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w5338, none, none, none, none,
  some w26, some w2, none, some w600, none, some w6205, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w689, none, some w580, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w13450, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w10180, some w350,
  none, some w1037, none, none, none, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, none, none, some w1583, some w1817, some w15186, some w123, some w176, none, none,
  none, none, some w201, some w82, some w1332, some w1272, some w1116, some w920, none, none, none, none,
  none, some w146, some w1402, some w1819, none, none, none, none, none, none, none, none,
  some w159, some w90, none, some w3170, none, none, none, none, none, none, none, some w200,
  some w113, some w13174, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24310, none, some w7827,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1581
]
private def group6_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 581592884545, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 581592880210,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 581525189140, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637877880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31837070657, 36345324321,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  32369885475, 36349231395, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36349555220, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 31837069637, 36349554981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 43774220406, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 43789867367, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271826452, 0, 2841977620, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735887992
]⟩

private def group6_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443874959, group6_pathWords11, 3, [1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group6_pathWords11.checked 17914443874959 = true from checked_of_cells (cells := group6_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w990, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w67, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w1233, some w4343, some w350,
  some w79, some w141, none, none, some w17, some w51, some w15, some w373, none, some w360, none, some w142,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w3272, some w1792, some w27794, some w162, some w365, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w24311, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1476, none, some w2590,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 581592896545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27792851505, 31837082657, 36345324321,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36345324306, 0, 45507564306, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27792847140, 32369881380, 36349227300, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271826721, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271555876, 0, 2841981220, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443875095, group6_pathWords12, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords12.checked 17914443875095 = true from checked_of_cells (cells := group6_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w3565, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w172, none, some w3730, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5520, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w3387, some w319, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, none, some w6961, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w6512, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2428, some w4972, none, some w25039,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w10086
]
private def group6_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 581469313585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 581525188900, 0, 700388444500, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18681913905, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18681913875, 22588918179, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 43795319124, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774277781, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1989816612, 2271847204, 0, 2735892820, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840864376
]⟩

private def group6_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443876887, group6_pathWords13, 3, [3, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords13.checked 17914443876887 = true from checked_of_cells (cells := group6_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells14 : List (Option (WordWitness 10)) := [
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
  none, none, none, some w1296, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords14 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2271847201, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443878935, group6_pathWords14, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords14.checked 17914443878935 = true from checked_of_cells (cells := group6_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w4137, some w14, some w11330, some w11342, some w350,
  some w1299, some w29245, none, none, some w9199, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, some w2743, some w11289, some w1583, some w1817, some w15186, some w123, some w93, none, none,
  none, none, some w8479, some w82, some w1332, some w1272, some w343, some w6183, none, none, none, none,
  none, some w8502, some w1402, some w6482, none, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10227,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w9336, some w5593,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14652, none, some w14823,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7824
]
private def group6_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632700465, 23211909921, 27686245697, 30663075137, 36345324321,
  41391973697, 43796305217, 0, 0, 13226121330, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18632700435, 22567938467, 27792851235,
  32369885475, 36349231395, 40926265635, 45507564563, 0, 0, 0, 0, 23245300500,
  27793175060, 31769375252, 36349555220, 41390601812, 45456237332, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304143892, 0, 2841014804, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2840859256
]⟩

private def group6_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443940367, group6_pathWords15, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords15.checked 17914443940367 = true from checked_of_cells (cells := group6_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w2911, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2007, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4137, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w2743, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, some w343, some w4619, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w5858, none, none, none, none, none, none,
  some w96, some w23, none, some w6171, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4972, none, some w3813,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w6430
]
private def group6_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 580430240305, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700389561940, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18632700465, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18632700435, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774347621, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43774347606, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271847204, 0, 2735896148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2841985656
]⟩

private def group6_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914443940375, group6_pathWords16, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group6_pathWords16.checked 17914443940375 = true from checked_of_cells (cells := group6_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w666, none, some w11, none, none,
  none, some w2, none, some w83, none, some w665, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, none, some w68,
  none, some w1544, none, none, none, none, none, none, some w5, some w4409, none, some w3729,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6088, some w6091, some w4771, some w3526, some w4573, some w3157, some w4589,
  some w79, some w41, none, none, some w17, some w4770, some w3525, some w4997, some w3156, some w4588, none, none,
  none, none, none, none, some w2970, some w368, some w297, some w4159, some w16, some w5592, none, none,
  none, none, some w73, some w22, some w622, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w896, some w10326, none, none, none, none, none, none,
  some w96, some w23, none, some w7420, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w5285, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17399, some w1140, none, some w17759, none, none, none, none,
  none, none, none, some w4753, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 580985135905, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 580985135890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 700386347365, 0, 0, 0, 0,
  0, 0, 517982987350, 580929169750, 0, 700386347350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9787775537, 15725917217, 19165455137, 22672941857, 27721835297, 31229322017, 36311769889,
  40926265905, 45507564577, 0, 0, 15729124674, 19165455122, 22672941842, 27721835282, 31229322002,
  36311769874, 0, 0, 0, 0, 0, 0, 23245308435, 27792851475,
  32369885715, 36349231635, 40926265875, 45456245267, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41390589797, 43793221989, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793221974, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774146137, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1948494166, 2309170262, 0, 2735883670, 0,
  0, 0, 0, 0, 0, 0, 2309165639, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914444136983, group6_pathWords17, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group6_pathWords17.checked 17914444136983 = true from checked_of_cells (cells := group6_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1604, some w4193, some w2308, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w4192,
  some w1607, some w172, some w62, some w32467, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w26201, none, some w1233, some w1297, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, some w622, none, none, some w326, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w1377, none, none, none, none, none, none, none, none,
  none, some w7971, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, some w149, some w3954, none, none, some w8453, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1684, some w2428, none, none, some w9177,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14589, none, none, some w14753, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords18 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361456114225, 444567231025, 516005730865, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444563958100,
  515953563220, 581525188900, 662249698900, 700390533460, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18679824945, 0, 27792851505, 32369885745, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 31769375012, 0, 0, 43774408276, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43774416231, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 1737073441, 1985585953,
  0, 0, 2841016353, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1704603940, 1989816612, 0, 0, 2841016356, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015603030, 0, 0, 2735901014, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914448069143, group6_pathWords18, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group6_pathWords18.checked 17914448069143 = true from checked_of_cells (cells := group6_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2223, some w646, none, some w38, some w32610, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w2056, none, none, none, none, none, some w4, none, some w68,
  none, some w194, none, none, none, none, none, none, some w5, none, none, some w2231,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25779, some w26013, some w18109, some w14, some w1233, some w5257, some w350,
  some w79, some w2302, none, none, some w17, some w26202, some w15, some w6457, some w4152, some w360, some w267, some w2397,
  none, none, none, none, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w26559, some w22, some w3532, some w503, some w3285, some w2902, none, none, none, none,
  none, some w87, some w2497, some w1188, some w2503, some w3860, none, none, none, none, none, none,
  some w96, some w23, some w4172, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w2257,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, none, none, some w3518, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group6_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444590543905, 516379005985, 0, 662372242465,
  702351496225, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 727300190500, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 727586116165, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 727260936310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9757423665, 15156728865, 18679825185, 23211909921, 27792851505, 32273683489, 36345324321,
  40926265905, 45456261921, 0, 0, 15729124674, 18679825170, 23211909906, 27786908994, 32273687874,
  36345324306, 41398265154, 45456261906, 0, 0, 0, 0, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23999295780,
  27793174820, 31769243940, 36349554980, 40105423140, 45474132260, 0, 0, 0, 0,
  0, 27793175109, 31834968645, 36349555269, 40391348805, 45474132549, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40066168950, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45471768888,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  0, 0, 2842133281, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group6_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914452263447, group6_pathWords19, 3, [0, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords19.checked 17914452263447 = true from checked_of_cells (cells := group6_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w3696, some w1, some w2356, some w3422, some w2554, some w3306, none, none, some w11, none, none,
  none, some w2355, some w3421, some w2553, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, some w32426, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w4207, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w3325, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14, some w245, some w3834, none,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w87, some w532, none, none, some w734, none, none, none, none, none, none,
  some w96, none, none, some w6170, none, none, none, none, none, none, none, none,
  none, some w6517, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, some w149, some w3954, none, none, some w11220, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w14564, some w4540, none, none, some w6419, none, none,
  none, none, none, none, some w24098, none, none, some w7285, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group6_pathWords20 : PathTable 10 := ⟨#[
  0, 156890405425, 251665994785, 311223231265, 363049100065, 444602098465, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 311223231250, 363049100050, 444602098450, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 700386408085, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386415975, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386408025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23211909921, 27188110113, 32285238049, 0,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 0, 0, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 43774150998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 43793290599, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 1737073441, 1985585953,
  0, 0, 2842133537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1772294725, 1989816901, 0, 0, 2737080165, 0, 0,
  0, 0, 0, 0, 2017606294, 0, 0, 2737080662, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group6_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914460652055, group6_pathWords20, 2, [0, 4, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group6_pathWords20.checked 17914460652055 = true from checked_of_cells (cells := group6_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w689, none, some w135, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w350,
  none, none, none, none, some w950, some w51, some w15, some w1689, some w1846, some w360, some w124, some w88,
  none, none, none, some w134, none, some w1583, some w1817, some w15186, some w123, some w93, none, none,
  none, none, some w787, some w82, some w1332, some w1272, none, some w474, none, none, none, none,
  none, some w992, some w1402, some w7365, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w4380, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2243, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 581525189140, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36345324321,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 27792851250, 32369885490,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27792851235,
  32369885475, 36349231395, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 31769375252, 36349555220, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 31837069637, 36349030725, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271847186, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914980745743, group6_pathWords21, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords21.checked 17914980745743 = true from checked_of_cells (cells := group6_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, some w135, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w3571, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w1233, some w1297, some w350,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w360, none, none,
  none, none, none, some w134, none, some w368, some w297, some w4159, some w16, some w92, none, none,
  none, none, some w73, some w22, some w622, some w503, none, some w474, none, none, none, none,
  none, some w87, some w532, some w1188, none, some w588, none, none, none, none, none, none,
  some w96, some w23, none, some w1377, none, none, none, none, none, none, none, some w115,
  some w35, some w6168, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w955,
  none, none, none, some w1296, none, some w4129, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4972, none, some w14755,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386219640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27792851505, 32369885745, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36345324306, 0, 0, 0, 0, 0, 18630611475, 0, 27792851475,
  32369885715, 36349231635, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36349554980, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138727, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164550945, 0, 0, 0,
  2271847201, 0, 2841985585, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271847204, 0, 2735904340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17914980745751, group6_pathWords22, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords22.checked 17914980745751 = true from checked_of_cells (cells := group6_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w989, none, none, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w1644, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1763, none, some w988, some w85, some w1015,
  none, none, none, some w522, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w18704, some w1554, some w19272, none, none, none, none,
  none, some w146, some w21, some w649, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, some w17199, none, some w9968,
  none, none, none, none, none, some w1181, none, none, none, some w6838, none, none,
  none, none, none, some w12717, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1198
]
private def group6_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690810145, 0, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32373949729, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27793175634, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 17807411619, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36899725620, 40926257460, 45489660212, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627546673, 0, 1164417585, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 1164417586, 0, 0,
  0, 0, 0, 2843104306, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844222756
]⟩

private def group6_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738842295, group6_pathWords23, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords23.checked 17918738842295 = true from checked_of_cells (cells := group6_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  none, none, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w26926, some w1690, some w1366,
  some w79, some w41, none, none, some w436, some w377, some w15, some w26925, some w1413, some w27832, none, some w1132,
  none, none, none, some w26122, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w895, some w28016, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w649, none, none, none, none, none, none, none, none,
  some w479, some w27835, none, none, none, none, none, none, none, none, none, some w662,
  some w35, none, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w9968,
  none, none, none, none, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, some w25657
]
private def group6_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  0, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810538577, 32373941329, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124626, 18630681362, 23211909906, 27810534722, 32373937474,
  36400469314, 0, 45507563826, 0, 0, 0, 17739184547, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373940564, 36899722020, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36400472406, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1164417585, 0, 0, 0,
  0, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2843103524
]⟩

private def group6_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738842199, group6_pathWords24, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords24.checked 17918738842199 = true from checked_of_cells (cells := group6_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w431, some w13376, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, some w18530, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, none, some w1387, some w988, some w85, some w1015,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w1196, none, none, none, none,
  none, some w638, some w21, some w649, some w1182, some w15473, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14482,
  none, none, some w3513, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w2162, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group6_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983196705, 582407706145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 32651892257, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373949794,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 40926057285, 45489460037, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135179297, 0, 0, 2023371809,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group6_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738844215, group6_pathWords25, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords25.checked 17918738844215 = true from checked_of_cells (cells := group6_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w9454, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w4026, some w31477, none, some w5382, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1740, some w377, some w15, none, none, none, none, some w88,
  none, none, none, some w26155, some w12808, none, none, none, none, some w93, none, none,
  none, none, some w1900, none, none, none, none, some w1451, none, none, none, none,
  none, none, none, none, none, some w2304, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17232, some w6838, some w4309, none,
  none, none, none, some w2436, none, none, none, some w23480, some w23631, none, none, none,
  none, some w2115, none, none, none, none, some w12500, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group6_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 582407578900, 0, 728120832340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 18541345187, 22567877027, 0,
  0, 0, 0, 45507564563, 0, 0, 0, 0, 23212995092,
  0, 0, 0, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507552021, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983000338, 1164417586, 1450812178, 0,
  0, 0, 0, 2843104274, 0, 0, 0, 1093040547, 1361476003,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  1450812180, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group6_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738844239, group6_pathWords26, 2, [1, 2, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords26.checked 17918738844239 = true from checked_of_cells (cells := group6_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, some w8049, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, some w9454, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, some w31480, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, some w31479, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, some w32576, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w25837, none, some w369, none, none, none, some w27837,
  none, some w141, none, none, none, some w377, none, none, none, some w15195, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w13024, none, some w11607, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3685,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w9968,
  none, none, none, some w4315, none, some w3134, none, none, none, some w6838, none, none,
  none, some w14657, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4971, none, some w5514,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords27 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 582407774740, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 582407766310, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 701490161560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10328094017, 0, 18630681377, 0, 0, 0, 36400485921,
  0, 45507564321, 0, 0, 0, 18630681362, 0, 0, 0,
  36400485394, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 36899729940, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1164417585, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 1164417586, 0, 0,
  0, 2306233106, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2271556116, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738844431, group6_pathWords27, 2, [0, 1, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords27.checked 17918738844431 = true from checked_of_cells (cells := group6_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, some w19656, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w15638, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w9456, none, none, none, none, none, none, none, some w4, some w3561, some w31476,
  none, some w1177, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w14, none, some w27465, some w1366,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, some w3985, some w27833, none, none, none, none, none, none,
  none, none, some w21, some w649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  some w2280, none, some w10008, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, some w515, some w2162, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group6_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 582407570785, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 582407513410,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 582407558740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 582407512645, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 23211909921, 0, 32651756897, 36899734065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 32373937700, 36400469540, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 1450812193, 0, 2023371361,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 2023371044, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group6_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738845207, group6_pathWords28, 2, [0, 3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords28.checked 17918738845207 = true from checked_of_cells (cells := group6_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, some w59, some w1424, none, some w11, none, none,
  some w26, some w2, some w285, none, some w422, some w8699, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w1249, some w2390, some w188,
  some w79, some w41, none, none, some w1740, some w377, some w15, some w1035, some w12959, some w607, some w124, some w88,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, none, none, some w546, none, none, none, none,
  none, some w2019, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2587, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517983327250, 582407836690,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175105, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 23211909906, 27793174850, 32652022802,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738846239, group6_pathWords29, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords29.checked 17918738846239 = true from checked_of_cells (cells := group6_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w698, none, some w422, some w8699, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, some w2835, some w31482,
  none, some w374, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, some w15139, some w1067,
  none, none, none, none, some w1740, some w377, some w15, none, some w12959, some w607, some w124, some w88,
  none, none, none, some w1173, some w12808, none, none, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w3401, some w27838, none, some w546, none, none, none, none,
  none, some w2019, some w86, some w7921, some w564, some w7991, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14611, some w4970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group6_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517983327250, 582407836690,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 582407823685, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 32651765057, 36946732353,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 0, 32652022802,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567877027, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32373957140, 36400488980, 0, 45507555860, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36899594565, 40926126405, 45489529157, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040734021, 2271420741, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group6_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738848271, group6_pathWords30, 3, [4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords30.checked 17918738848271 = true from checked_of_cells (cells := group6_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w1424, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, some w2390, some w188,
  some w79, some w41, none, none, some w17, some w377, some w15, none, some w254, some w2757, none, none,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w266, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, some w6400, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w4752, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group6_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 582407836705, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 32652022817, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 32373957954,
  36400489794, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 2023372321,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2306224420, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group6_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738848279, group6_pathWords31, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords31.checked 17918738848279 = true from checked_of_cells (cells := group6_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, none, none, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w31475, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, none, none, none, none, none, none, none, some w1454, some w31474, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, some w32431, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, some w22, some w352, some w10223, none, none, none, none, none, none,
  none, some w146, some w21, some w649, none, none, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, some w6050, some w515, some w2162, none, none,
  none, none, none, none, none, some w11094, some w2282, some w12572, none, none, none, none,
  none, none, none, none, some w17483, some w4974, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group6_pathWords32 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 582407497060, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987590, 582407497030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 700387190680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36400468564, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 1738158372, 2023371044, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 1738158373, 2023371045, 2275029285, 0, 0, 0, 0,
  0, 0, 0, 0, 2040730182, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group6_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738850455, group6_pathWords32, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords32.checked 17918738850455 = true from checked_of_cells (cells := group6_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, some w31481, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, some w2695,
  none, some w3012, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, some w369, some w2883, none, none, none,
  none, some w29892, none, none, none, some w377, some w3825, none, none, none, none, some w29891,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, none, none, some w2507, none, none, none, none,
  none, none, none, none, none, some w29889, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w9088, none, some w9972,
  some w2280, none, none, none, none, some w3134, none, none, none, some w17275, some w4309, none,
  none, none, none, some w9182, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, none, none, some w8457,
  none, none, none, none, none, none, none, none, none, some w25655
]
private def group6_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 582407775265, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 18630681377, 22657213217, 0, 0, 0,
  0, 45489607457, 0, 0, 0, 18630681362, 22657213202, 0, 0,
  0, 0, 45489607442, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 0, 0, 45489664292, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45489594677, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610769457, 0, 1182376737, 1450812193, 0, 0,
  0, 0, 2843104033, 0, 0, 0, 1182376722, 1450812178, 0,
  0, 0, 0, 2843104018, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 0, 0, 2843104036, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2843099701
]⟩

private def group6_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738850583, group6_pathWords33, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords33.checked 17918738850583 = true from checked_of_cells (cells := group6_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w136, none, some w793, some w9454, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, some w1244, some w8698,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w377, some w3825, none, some w9273, some w2501, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1900, none, some w2675, some w266, none, none, none, none, none, none,
  none, none, some w86, some w1978, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1645,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17275, some w4309, none,
  some w24189, some w2587, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12500, none, some w1685, some w6060, none, none,
  none, none, none, none, none, none, some w14611, some w1686, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group6_pathWords34 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 582407497285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630681362, 22657213202, 0, 32373937250,
  36899733810, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212995092,
  0, 32651683412, 36946650708, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182376722, 1450812178, 0,
  2040730722, 2306233362, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812180, 0, 2023371284, 2275029524, 0, 0, 0, 0, 0,
  0, 0, 0, 2040734021, 2309169477, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group6_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738852367, group6_pathWords34, 2, [1, 3, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords34.checked 17918738852367 = true from checked_of_cells (cells := group6_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w758,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w448, none, some w914,
  some w80, some w982, none, none, some w17, some w377, some w15, some w1550, none, some w988, some w85, some w1015,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1100, none, none, none, none, none, none,
  some w693, some w23, some w1175, some w7990, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w250, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27793175585, 0, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23211909906, 27182930034, 0,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40921805910, 45485208662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2271560481, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738907703, group6_pathWords35, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords35.checked 17918738907703 = true from checked_of_cells (cells := group6_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, some w19656, none, some w11, none, none,
  none, some w2, none, none, some w1117, some w15638, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w9456, none, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, some w32494, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w369, some w14, none, none, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, none, none, some w7376, none, some w1506, none, none, none, none,
  none, none, none, some w649, none, some w1676, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w5288,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9968,
  some w2280, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, none, none, some w2162, none, some w3383,
  none, none, none, none, none, none, none, some w631, none, some w25650, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 582407570785, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 582407513410,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 582407558740, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 700454283160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630681377, 23211909921, 0, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  0, 0, 36946667300, 0, 45507547940, 0, 0, 0, 0,
  0, 0, 0, 36400468549, 0, 45507547717, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417585, 1450812193, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 0, 0, 2275029284, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 2309165637, 0, 2843087429, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738908695, group6_pathWords36, 2, [0, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords36.checked 17918738908695 = true from checked_of_cells (cells := group6_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w1370, none, some w1125, none, some w11, none, none,
  none, some w2, none, none, none, some w745, none, none, none, none, none, none,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w26696, none, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, some w1694, none,
  none, none, none, none, some w1741, some w26689, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w1241, none, none, none, none, none, none,
  some w693, some w23, some w1200, some w1390, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24420, none, some w25636, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434902833265, 0, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 0, 0, 0, 0, 0, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181427057, 0, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 41390925122, 0, 0, 0, 0, 0, 22583675299, 27181283747,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507228229, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 40920884310, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305893462, 0, 2842764374, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738874903, group6_pathWords37, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group6_pathWords37.checked 17918738874903 = true from checked_of_cells (cells := group6_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4336, some w281, some w5269,
  some w418, some w141, none, none, some w17, some w377, some w15, some w373, none, some w246, none, some w142,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27810550817, 32373953569, 36400485409,
  41397146657, 45507564321, 0, 0, 15729124674, 18630681362, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738973463, group6_pathWords38, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group6_pathWords38.checked 17918738973463 = true from checked_of_cells (cells := group6_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, some w4441, none, none,
  some w26, some w2, some w698, none, some w793, some w473, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w31, none, some w3313,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w377, some w15, none, none, some w2501, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1900, none, none, some w5020, none, some w1451, none, none, none, none,
  none, none, none, some w1978, none, some w739, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6838, some w4309, none,
  none, some w2587, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w12500, none, none, some w6060, none, some w3138,
  none, none, none, none, none, none, none, some w17565, none, some w17919, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  728117699905, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690800965, 0, 591152947525, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630681362, 23211909906, 0, 0,
  36899733810, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212995092,
  0, 0, 36947059220, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164417586, 1450812178, 0,
  0, 2306233362, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812180, 0, 0, 2275029524, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 2306023749, 0, 2842894661, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738975247, group6_pathWords39, 2, [1, 3, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords39.checked 17918738975247 = true from checked_of_cells (cells := group6_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, none, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, none, some w319, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w2675, some w7919, some w1239, some w8627, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6836,
  none, none, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 0, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32651683412, 36896319060, 40922850900, 45486253652, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32651682902, 36896318550, 40922850390, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1114085937, 0, 0, 0,
  2306233377, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738975255, group6_pathWords40, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords40.checked 17918738975255 = true from checked_of_cells (cells := group6_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w4146, none, some w1366,
  some w418, some w41, none, none, some w17, some w377, some w15, none, none, some w246, none, none,
  none, none, none, none, none, some w277, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w638, some w21, some w649, none, some w189, none, none, none, none, none, none,
  some w693, some w2295, some w181, some w2350, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181685297, 0, 36899734065,
  41397146657, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 0, 27181681059,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 45507351109, 0, 0, 0,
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
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739038743, group6_pathWords41, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group6_pathWords41.checked 17918739038743 = true from checked_of_cells (cells := group6_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w84, none, none, none, some w11, none, none,
  some w26, some w2, some w285, some w83, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w1366,
  some w79, some w41, none, none, some w1740, some w377, some w203, some w2494, none, some w2501, some w124, some w88,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w1900, some w82, none, none, none, none, none, none, none, none,
  none, some w2019, some w86, some w1978, some w1948, none, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w7773, some w149, none, none, none, none, none, none, none, none, some w17305, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w17388
]
private def group6_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 434991899410, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065,
  40926265905, 45507564577, 0, 0, 15728006162, 18630681362, 22675038994, 27187061522, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 41391572837, 0, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1417257761, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 1417257746, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158405
]⟩

private def group6_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739104287, group6_pathWords42, 3, [0, 1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group6_pathWords42.checked 17918739104287 = true from checked_of_cells (cells := group6_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, none, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w203, some w2494, none, none, none, none,
  none, none, none, some w522, none, some w8486, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w10223, some w7401, none, none, none, none, none,
  none, some w146, some w21, some w649, some w896, none, none, none, none, none, none, none,
  some w159, some w3666, some w8581, none, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, some w6050, none, some w2162, none, none,
  none, none, none, none, none, some w11094, none, some w12572, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group6_pathWords43 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 0, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36400468564, 41390593652, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 41390593142, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 1738158372, 0, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 1738158373, 0, 2275029285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group6_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739104407, group6_pathWords43, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords43.checked 17918739104407 = true from checked_of_cells (cells := group6_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w700,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w281, some w5269,
  some w4372, some w1335, none, none, some w17, some w377, some w203, some w2494, none, some w2340, none, some w1348,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, some w896, some w1675, none, none, none, none, none, none,
  some w693, some w28005, some w1708, some w29884, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w24424, none, some w25644, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5491, none, some w25643, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 32373953569, 36400485409,
  41395057697, 45507433249, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390589797, 45507420469, 0, 0, 0,
  0, 0, 0, 32651682902, 36897428310, 40923960150, 45487362902, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306102049, 0, 2842972961, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2842960726, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739104535, group6_pathWords44, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group6_pathWords44.checked 17918739104535 = true from checked_of_cells (cells := group6_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w915, some w84, some w59, some w1424, none, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  none, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w202, some w2442, some w2390, some w28011,
  some w1646, some w29887, none, none, some w17, some w377, some w203, some w2494, some w254, some w28010, some w1621, some w29886,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, some w165, none, none, none, none,
  none, some w638, some w21, some w1691, some w160, some w1950, none, none, none, none, none, none,
  some w693, some w23, none, some w1923, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7773, none, none, some w4751, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2429, none, some w7829, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 582407836705, 0,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22675039009, 27187061537, 32652022817, 36897645345,
  40924177185, 45487579937, 0, 0, 15729124674, 18630681362, 22675038994, 27187061522, 32373957954,
  36897645330, 40924177170, 45487579922, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36899590725, 40926122565, 45489525317, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417257761, 0, 0,
  2269471521, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271416901, 0, 2843095621, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739108375, group6_pathWords45, 3, [0, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group6_pathWords45.checked 17918739108375 = true from checked_of_cells (cells := group6_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w6544, none, none, none, some w11, none, none,
  some w26, some w2, some w285, some w5886, none, none, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w782,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, some w369, some w14, some w302, none, none,
  none, none, none, none, none, some w377, some w15, some w303, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1900, some w26769, none, none, none, none, none, none, none, none,
  none, some w2019, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12443, none, some w9096,
  some w2280, some w8393, none, none, none, none, none, none, none, some w14491, some w4309, some w17362,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w23774, some w23910, none, none, none, none,
  none, none, none, none, none, some w17388
]
private def group6_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435815068225, 0, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435815067970, 0, 0,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 18630681377, 23211909921, 27238441761, 0, 0,
  0, 0, 0, 0, 0, 18630681362, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212995092,
  27239526932, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810537797, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609720881, 0, 1165599521, 1450812193, 1702470433, 0,
  0, 0, 0, 0, 0, 0, 1165599506, 1450812178, 1702470418,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1469723156, 1738158612, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158405
]⟩

private def group6_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739366431, group6_pathWords46, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords46.checked 17918739366431 = true from checked_of_cells (cells := group6_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w2352, some w1, some w1798, some w137, some w2033, none, none, none, some w11, none, none,
  none, some w1797, some w136, some w2032, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w2457, none, none, none, none,
  none, none, none, none, none, none, some w2563, some w32425, none, none, none, none,
  none, none, none, none, none, some w2567, none, none, none, none, none, none,
  none, none, none, none, none, some w25788, none, some w26230, some w2883, some w26645, none, none,
  none, none, none, none, none, some w26229, some w3825, some w26644, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, some w7868, none, none, none, none, none, none, none, none,
  none, some w638, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12443, none, some w9096,
  some w2280, some w8393, none, none, none, none, none, none, none, some w14491, some w4309, some w17362,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14530, some w6050, none, none, none, none,
  none, none, none, none, none, some w5487
]
private def group6_pathWords47 : PathTable 10 := ⟨#[
  0, 156321225265, 251665994785, 302116348705, 362514326305, 430965367585, 0, 0, 0,
  728121033265, 0, 0, 0, 302116348690, 362514326290, 430965367570, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403415, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249432440, 700386269080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386269065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9770080817, 0, 18882339617, 22657213217, 26935403297, 0, 0,
  0, 0, 0, 0, 0, 18882339602, 22657213202, 26935403282, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  27239526692, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609720881, 0, 1165599521, 1450812193, 1702470433, 0,
  0, 0, 0, 0, 0, 0, 1165599506, 1450812178, 1702470418,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1469722916, 1738158372, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661
]⟩

private def group6_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918739374615, group6_pathWords47, 2, [0, 1, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords47.checked 17918739374615 = true from checked_of_cells (cells := group6_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, none, none, none,
  some w26, some w2, none, none, none, some w15616, some w354, some w15725, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w15761,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w19950, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17967, some w130, some w5237, some w14, none, none, some w27560,
  some w2344, some w29373, none, none, some w18055, some w5798, some w15, none, none, some w2501, some w124, some w771,
  none, none, none, none, none, none, none, some w2758, some w123, some w93, none, none,
  none, none, some w18208, some w82, none, none, none, none, none, none, none, none,
  none, some w18364, some w86, some w1978, none, some w19273, none, none, none, none, none, none,
  some w18528, some w90, some w18843, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w18841, some w15474,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2587, some w398, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w17634, some w1141, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group6_pathWords48 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 0, 565483820050,
  662372242450, 702385902610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727834694200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9539380545, 15729124673, 18630673185, 23211909921, 0, 0, 35342738753,
  41398265153, 43899118913, 0, 0, 15191135250, 18630673170, 23211909906, 0, 0,
  36899733810, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212864020,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808440645, 32373940549, 36400472389, 0, 45491626309, 0, 0, 0,
  0, 0, 0, 32618189910, 36946711638, 40671253590, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 40639926840, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2306233362, 2557891602, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995448,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group6_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747230735, group6_pathWords48, 3, [1, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords48.checked 17918747230735 = true from checked_of_cells (cells := group6_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w4191, some w132, some w4408, none, some w11, none, none,
  some w26, some w2, some w285, some w4190, some w131, some w4407, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w5615,
  some w650, some w19867, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, some w8477, none, none, some w1366,
  none, some w41, none, none, none, none, some w12813, none, none, some w2501, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1978, none, some w1542, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14449, none, none,
  some w2280, none, none, some w1089, none, some w1181, none, none, none, none, some w4309, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686, none, some w12652, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group6_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 435007628050, 508224447250, 568386495250,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 567493171045, 662265169765, 700638074725, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 22690767649, 0, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 22690767634, 0, 0,
  36899733810, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 36400472389, 0, 43789879141, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612866609, 0, 0, 1450812193, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 1450812178, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477, 0, 2736031589, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group6_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755619359, group6_pathWords49, 2, [0, 1, 4, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords49.checked 17918755619359 = true from checked_of_cells (cells := group6_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w4191, some w132, some w4408, none, some w13, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w18209, some w245, some w1344, some w914,
  some w80, some w982, none, none, some w17, some w377, some w26488, some w258, some w708, some w988, some w85, some w1015,
  none, none, none, none, some w12830, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w1484, some w734, none, none, none, none, none, none,
  some w693, some w23, some w882, some w19063, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2325, none, none, some w250, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group6_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435007628065, 508224447265, 568386495265, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23212868385, 27188110113, 31764027953, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23212868370, 27188110098, 31764027954,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 23212868115, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390590070, 43774151030, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450722081, 0, 0,
  2271560481, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group6_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755619383, group6_pathWords50, 3, [0, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group6_pathWords50.checked 17918755619383 = true from checked_of_cells (cells := group6_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w3439, some w32444, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, some w3198, some w32436,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w8477, some w245, some w1344, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w12813, some w258, some w708, some w12972, none, none,
  none, none, none, some w26275, some w12830, some w26913, some w7338, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, some w352, some w10223, some w8584, some w7415, none, none, none, none,
  none, some w146, some w21, some w649, some w1484, some w734, none, none, none, none, none, none,
  some w159, some w3666, some w882, some w8596, none, none, none, none, none, none, none, some w200,
  some w35, some w29112, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group6_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249498500, 700387326340, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 662249490550, 700387199350, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22690767649, 27188110113, 31764027953, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22690767634, 27188110098, 31764027954,
  35524155954, 0, 0, 0, 0, 0, 19486102035, 23212868115, 27808518675,
  31761664419, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 32373936724, 36400468564, 41391843204, 43774207876, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 41390590070, 43774199926, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43774199959, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group6_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755619479, group6_pathWords51, 3, [6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group6_pathWords51.checked 17918755619479 = true from checked_of_cells (cells := group6_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4191, some w132, some w4408, some w2466, some w32584, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, some w32887,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, some w32876, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w26914, some w281, some w5269,
  none, some w29905, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w27451, some w23, none, some w3297, none, none, none, none, none, none, none, some w115,
  none, some w4626, none, none, none, none, none, none, none, none, none, some w29894,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11090, some w24184, some w4315, none, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12545, some w1140, none, some w10095, none, none, none, none,
  none, none, none, some w24212, none, some w351, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group6_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435007628065, 508224447265, 568386495265, 662320940065,
  701530473505, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834628680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27808518945, 32373953569, 36400485409,
  0, 45491704609, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32619238230, 36946650198, 0, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45489664584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736725281, 2038715169,
  2306233121, 0, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 2309170262, 0, 2844009302, 0,
  0, 0, 0, 0, 0, 0, 2216768871, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group6_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755619607, group6_pathWords52, 2, [0, 5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords52.checked 17918755619607 = true from checked_of_cells (cells := group6_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w30092, some w1, some w3, some w30374, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w4, some w2455, some w5615,
  some w2226, some w32454, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w2464, some w32448, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w32447, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8477, none, some w27452, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w21, some w649, none, some w4820, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  none, some w7970, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, none, some w24185, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6058, some w631, none, some w1896, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w351, none, none, none, none, none, none,
  none, none, none, some w17763
]
private def group6_pathWords53 : PathTable 10 := ⟨#[
  0, 164626930225, 251665994785, 298089816865, 369980054065, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 507363629125, 567493171045, 662249568325, 700388448325, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249559175, 700388296855, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296825,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22690767649, 0, 32619455025, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 36400468549, 0, 43774277701, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 43774268551, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 0, 2038715937,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040730181, 2309165637, 0, 2844222021, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735891784
]⟩

private def group6_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755621399, group6_pathWords53, 2, [0, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords53.checked 17918755621399 = true from checked_of_cells (cells := group6_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30378, some w4191, some w132, some w4408, none, some w32889, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, some w32888, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w18, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, some w245, some w27454, some w188,
  none, none, none, none, none, none, none, some w258, some w27453, some w12972, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w23334, none, none,
  none, some w149, some w3955, some w1089, none, none, none, none, none, none, none, some w312,
  some w8404, some w24460, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w24183, some w1140, none, none, none, none, none, none,
  none, none, none, some w12560
]
private def group6_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370350195745, 435007628065, 508224447265, 568386495265, 0,
  727867286305, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 727867286290, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 27188110113, 32619455265, 36946990113,
  0, 0, 0, 0, 0, 0, 0, 27188110098, 32619455250,
  35524155954, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612988465, 0, 0, 0, 1737073441, 2017813281,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2017813266, 2309186882, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2038702390, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216770199
]⟩

private def group6_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755623447, group6_pathWords54, 2, [0, 1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords54.checked 17918755623447 = true from checked_of_cells (cells := group6_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w30389, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, some w30388, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, some w2695,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3825, some w26655, some w2669, some w27576, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w321, some w4593, none, none, none, none, none, none, none, none, none, some w376,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4309, some w17346,
  some w11099, some w24219, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, some w6058, some w631, none, none, none, none,
  none, none, none, none, some w17483, some w4974, none, none, none, none, none, none,
  none, none, none, some w4119
]
private def group6_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370583118625, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 370583118610, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 582407496805, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 22657213202, 26985734930, 31751512850,
  35542115090, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36400468550, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450812178, 1686741778,
  1984469554, 2221382194, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 2040730181, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 2040730182, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170279
]⟩

private def group6_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755627543, group6_pathWords55, 2, [1, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords55.checked 17918755627543 = true from checked_of_cells (cells := group6_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w1489, some w1, some w3, some w3701, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, some w1513, some w32464,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1494, some w269, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8477, some w245, none, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w649, none, some w29136, none, none, none, none, none, none,
  none, some w23, none, some w3547, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1794,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2280, some w149, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w631, none, some w11179, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w7816
]
private def group6_pathWords56 : PathTable 10 := ⟨#[
  0, 169202981425, 251665994785, 298089816865, 371284548145, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 662249636950, 700389622870, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22690767649, 27188110113, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36400468549, 0, 43774351429, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 0, 43774346326, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450812193, 1737073441, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 0, 2735896645, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737268040
]⟩

private def group6_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755684887, group6_pathWords56, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords56.checked 17918755684887 = true from checked_of_cells (cells := group6_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, some w4191, some w132, some w4408, none, some w1516, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w1937, none, none, none, none, none, none, some w5, some w173, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8477, some w26732, none, some w1366,
  none, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w649, none, some w189, none, none, none, none, none, none,
  none, some w2295, none, some w2350, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w37,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23682, some w4966, none, some w8409, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w7796, none, some w9181, none, none,
  none, none, none, none, none, some w1372, none, some w6083, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w25641
]
private def group6_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 435007628065, 508224447265, 568386495265, 0,
  728069731105, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 22690767649, 27188097825, 0, 36899734065,
  0, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36400468549, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 0, 36896318550, 0, 45486253142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418294049, 1699246881, 0,
  2220258081, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2306019909, 0, 2842890821, 0, 0,
  0, 0, 0, 0, 0, 2268144726, 0, 2842895446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842890824
]⟩

private def group6_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755750423, group6_pathWords57, 2, [0, 4, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords57.checked 17918755750423 = true from checked_of_cells (cells := group6_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, some w1300, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w127,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, none, none, none, some w2442, some w1344, some w1366,
  none, none, none, none, none, none, none, some w2494, some w708, some w12972, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14449, none, none,
  none, some w149, some w8400, some w24222, none, none, none, none, none, none, none, some w312,
  some w8399, some w24221, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11118, some w1140, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group6_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 371322364690, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 0, 0, 0, 27187061537, 31764027953, 36899734065,
  0, 0, 0, 0, 0, 0, 0, 27187061522, 31764027954,
  35524155954, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 612866609, 0, 0, 0, 1737073441, 1955177249,
  2222564129, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1955177234, 2222564114, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2040734806, 2309170262, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group6_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755881495, group6_pathWords58, 2, [0, 1, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords58.checked 17918755881495 = true from checked_of_cells (cells := group6_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, some w1986, some w32429,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w638, none, some w649, some w1484, some w734, none, none, none, none, none, none,
  none, some w23, some w6156, some w5857, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5487, none, some w631, some w24808, some w6419, none, none,
  none, none, none, none, none, some w1140, some w612, some w12660, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499, some w2018, none, none, none, none, none, none, none, none,
  none, some w11175
]
private def group6_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 662249441110, 700386416470, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 0, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 0, 36946650198, 41391785814, 43774150486, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1738158661, 0, 2309165637, 2586986613, 2737080165, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 2737080150, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848,
  2735883640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883641
]⟩

private def group6_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918756143639, group6_pathWords59, 2, [4, 5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords59.checked 17918756143639 = true from checked_of_cells (cells := group6_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, some w19427, none, none, none, none, some w13, none, none,
  none, some w2085, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w18374, some w15134, some w914,
  some w80, some w982, none, none, some w17, some w377, some w4141, none, some w18529, some w988, some w85, some w1015,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3958, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group6_pathWords60 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 371642217505, 0, 0, 0, 0,
  728121033505, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 28044833825, 32621544225, 36899734305,
  40926266145, 45489668897, 0, 0, 15729124674, 18630681362, 23227638546, 0, 32621544210,
  36899734290, 40926266130, 45489668882, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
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
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309178727, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group6_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805951031, group6_pathWords60, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords60.checked 17918805951031 = true from checked_of_cells (cells := group6_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, none, none, none, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, some w30773,
  some w1698, some w31294, none, none, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w553, some w4999, some w484, some w6475, none, none, none, none, none, none,
  none, some w26959, some w1945, some w27631, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4964, some w6050, some w515, some w2162, none, none,
  none, none, none, none, none, some w11094, some w2282, some w12572, none, none, none, none,
  none, none, none, none, some w17484, some w2143, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group6_pathWords61 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 448717328980,
  509115306580, 577566347860, 0, 0, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23212994852,
  28044833060, 31819706660, 36097896740, 0, 0, 0, 0, 0, 0,
  0, 28044833061, 31819706661, 36097896741, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450812196, 1738158372, 2023371044, 2275029284, 0, 0, 0, 0, 0,
  0, 0, 1738158373, 2023371045, 2275029285, 0, 0, 0, 0,
  0, 0, 0, 0, 2040730198, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group6_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805951127, group6_pathWords61, 2, [3, 4, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords61.checked 17918805951127 = true from checked_of_cells (cells := group6_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w2351, some w1, some w2086, none, some w30774, some w1656, some w31295, none, some w11, none, none,
  none, some w2085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w2609, none,
  none, none, none, some w67, none, none, none, none, none, some w2610, some w198, some w2773,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w3324, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w2566, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w4142, some w4336, some w281, some w5269,
  some w79, some w141, none, none, some w17, some w377, some w4141, some w26960, some w3062, some w27632, none, some w142,
  none, none, none, none, none, none, some w4156, some w362, some w16, some w381, none, none,
  none, none, some w553, some w4999, some w27456, some w2500, some w162, some w2507, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, some w1054, none, none, none, none, none, none, none, none, some w348, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4315, none, some w3134, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2245
]
private def group6_pathWords62 : PathTable 10 := ⟨#[
  0, 156070550065, 251665994785, 298105545505, 0, 448717345825, 509115323425, 577566364705, 0,
  728121033265, 0, 0, 0, 298105545490, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371642216740, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  448717328965, 509115306565, 577566347845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 700386207895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23227638561, 27810550817, 32373953569, 36400485409,
  40926265905, 45507564321, 0, 0, 15729124674, 18630681362, 23227638546, 28044834114, 31819707714,
  36097897794, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  32621543955, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  28044833060, 32621539620, 36899729700, 40926261540, 45489664292, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774137991, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233121, 0, 2843104033, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883624
]⟩

private def group6_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805951255, group6_pathWords62, 3, [0, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group6_pathWords62.checked 17918805951255 = true from checked_of_cells (cells := group6_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group6_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w2086, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2085, some w698, none, some w793, some w9454, none, some w50, none, none, none, none,
  some w30269, none, none, none, none, some w56, none, none, none, none, some w6978, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w6987, some w944, some w6996,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w7012, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w6583, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4141, none, some w15133, some w2501, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w86, some w1978, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w268,
  none, some w2452, none, none, none, none, none, none, none, none, none, some w114,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4309, none,
  some w2427, some w12563, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14611, some w1686, none, some w25654, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w9156
]
private def group6_pathWords63 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298105545505, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298105545490, 361107130210, 0, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 0, 361086089635, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371642216980, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  448717332805, 509115310405, 577566351685, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 700637866135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637866105,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 23227638546, 0, 32621543730,
  36899733810, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373940549, 36400472389, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 0, 43789866631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450812178, 0,
  1988731666, 2256118546, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2040734021, 2309169477, 0, 2843091269, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866664
]⟩

private def group6_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918805953039, group6_pathWords63, 2, [1, 4, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group6_pathWords63.checked 17918805953039 = true from checked_of_cells (cells := group6_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch21 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group6_seed0, group6_seed1, group6_seed2, group6_seed3, group6_seed4, group6_seed5, group6_seed6, group6_seed7, group6_seed8, group6_seed9, group6_seed10, group6_seed11, group6_seed12, group6_seed13, group6_seed14, group6_seed15, group6_seed16, group6_seed17, group6_seed18, group6_seed19, group6_seed20, group6_seed21, group6_seed22, group6_seed23, group6_seed24, group6_seed25, group6_seed26, group6_seed27, group6_seed28, group6_seed29, group6_seed30, group6_seed31, group6_seed32, group6_seed33, group6_seed34, group6_seed35, group6_seed36, group6_seed37, group6_seed38, group6_seed39, group6_seed40, group6_seed41, group6_seed42, group6_seed43, group6_seed44, group6_seed45, group6_seed46, group6_seed47, group6_seed48, group6_seed49, group6_seed50, group6_seed51, group6_seed52, group6_seed53, group6_seed54, group6_seed55, group6_seed56, group6_seed57, group6_seed58, group6_seed59, group6_seed60, group6_seed61, group6_seed62, group6_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
