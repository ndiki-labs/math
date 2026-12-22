module
import all RamseyC11.EightEdgeEars.Part01
import all RamseyC11.CliqueEarChecking
import all RamseyC11.FiveClique.Part02
import all RamseyC11.TriangleFree.Part01

import all RamseyC11.EightEdgeEars.Part04Segment004


section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group9_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w59, some w1125, none, some w11, none, none,
  none, some w2, some w136, none, none, some w745, none, some w3740, none, none, none, some w4015,
  some w6975, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w311, none, some w2706, none, none, none, none, none, some w4, some w1244, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w789,
  none, none, none, none, none, none, none, some w3086, none, none, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w10136, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, some w6930, some w4802, some w19306,
  none, none, none, some w18123, some w1741, some w7862, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w3844, some w3409, some w165, none, none, none, none,
  none, some w87, some w21, some w2813, some w160, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w1200, some w5596, none, none, none, none, none, none, none, some w18741,
  some w4614, none, none, none, none, none, none, none, none, none, some w18976, some w6175,
  none, none, none, none, none, none, none, none, none, some w19115, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w14537, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9190
]
private def group9_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 517983327265, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 297998453155, 370476026275, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591147398740, 0, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 26880940145, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  36946671170, 40920900930, 45507229250, 0, 0, 0, 18825578915, 22583675299, 26878642595,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946997540, 40920884820, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40920884310, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946985495, 41396027927, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395954040, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43859974025, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1645709731, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201766
]⟩

private def group9_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559020055, group9_pathWords0, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords0.checked 17901559020055 = true from checked_of_cells (cells := group9_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, some w661, none, none, none, some w2929, none, none, none, some w1360,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w2910, some w3717, none, some w15777, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w1955, none, none, some w8760,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, some w4576, some w1673, some w188,
  some w1483, some w41, none, none, some w436, some w51, some w15, some w3274, some w3836, some w3670, some w7943, some w30045,
  none, none, none, some w1994, some w2073, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w6921, some w6933, some w28565, some w165, none, none, none, none,
  none, some w400, some w11387, some w9326, some w160, some w2766, none, none, none, none, none, none,
  some w9274, some w3995, some w15295, some w19312, none, none, none, none, none, none, none, some w9313,
  some w4815, none, none, none, none, none, none, none, none, none, some w9352, some w4010,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, none, none, none, some w12739, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords1 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 728120890690, 0, 0, 0, 296661518755, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  517983326500, 591152959780, 0, 728117956900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 728117629990, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 27793175121, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373957906,
  36947059986, 40926123330, 45507372306, 0, 0, 0, 18562386339, 21783611811, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36946989348, 40923189540, 45507555620, 0, 0, 0, 0,
  0, 27793175061, 32373957141, 36947059221, 40926122565, 45507555861, 0, 0, 0,
  0, 0, 0, 32373937446, 36946662438, 40922862630, 45507351846, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390785127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 43777271416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 0, 0, 0, 2844209685, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559110359, group9_pathWords1, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords1.checked 17901559110359 = true from checked_of_cells (cells := group9_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, some w13351, some w1189, none, some w11, none, none,
  some w8662, some w2, some w11646, some w83, some w1117, some w31674, none, some w9508, none, none, none, none,
  some w13295, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w6994, none, none, some w67, none, none, none, none, none, some w30493, some w3561, some w5620,
  none, some w32998, none, none, none, none, none, none, some w6556, none, none, some w33002,
  none, none, none, none, none, none, none, some w31675, none, none, none, none,
  none, none, none, none, none, none, some w32149, none, none, none, none, none,
  none, none, none, none, none, some w32579, none, none, none, none, none, none,
  none, none, none, none, none, none, some w18072, some w1310, some w202, some w6106, some w281, some w15231,
  some w4372, some w1335, none, none, some w17, some w51, some w203, some w692, some w10192, some w1693, some w28766, some w1348,
  none, none, none, some w2741, some w3056, some w18247, none, none, some w16, some w19316, none, none,
  none, none, some w73, some w22, some w3985, some w9320, some w162, some w1506, none, none, none, none,
  none, some w9226, some w21, some w4794, some w28573, some w1675, none, none, none, none, none, none,
  some w1283, some w9319, some w28578, some w15499, none, none, none, none, none, none, none, some w18726,
  some w28768, none, none, none, none, none, none, none, none, none, some w18948, some w29310,
  none, none, none, none, none, none, none, none, none, some w19078, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  some w17473, some w24455, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w24265, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group9_pathWords2 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 517983257185, 591150871585, 0,
  728121033265, 0, 0, 251665864210, 298089816850, 369697064770, 434991899410, 517983003970, 591150741010,
  0, 728118944050, 0, 0, 0, 0, 369673865635, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983265060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  417223711285, 517983003205, 591147394885, 0, 728118747445, 0, 0, 0, 0,
  0, 0, 517983257110, 0, 0, 728118931990, 0, 0, 0,
  0, 0, 0, 0, 591150846535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662320522360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701523707785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729115745, 17825307185, 22675039009, 26381687345, 32373953569, 36946920033,
  41395057697, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373954066,
  36946666818, 41394927122, 45507433234, 0, 0, 0, 17740302755, 23123691939, 26076481955,
  0, 0, 40926265875, 45507421715, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946927908, 40926261540, 45507547940, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36946666053, 40923980085, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36946919958, 40924164630, 45507420950, 0, 0,
  0, 0, 0, 0, 0, 36946666055, 41395032647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390843000, 43845231736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43778197385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  2023372098, 2309182994, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2269274421, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group9_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559238423, group9_pathWords2, 3, [1, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group9_pathWords2.checked 17901559238423 = true from checked_of_cells (cells := group9_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w4017, some w84, some w634, none, none, some w208, none, none,
  some w26, some w2, some w4836, some w83, some w422, none, none, some w207, none, none, none, none,
  some w8007, none, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2835, some w252,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w17985, some w130, some w14941, some w202, some w2075, some w1503, some w1067,
  some w1646, some w4831, none, none, some w3142, some w51, some w203, some w5529, none, some w607, some w1621, some w88,
  none, none, none, some w1173, none, some w8483, none, none, some w2895, some w93, none, none,
  none, none, some w201, some w82, some w3401, some w266, none, some w546, none, none, none, none,
  none, some w239, some w86, some w3540, some w564, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w9411, none, none, none, none, none, none, none, some w18740,
  some w2024, none, none, none, none, none, none, none, none, none, some w18975, some w1769,
  none, none, none, none, none, none, none, none, none, some w19114, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w4962, none, none, none, none, none, none, none, none, none, some w2380
]
private def group9_pathWords3 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 362800625185, 434991899425, 517983069505, 0, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370350257170, 434991899410, 517983327250, 0,
  0, 728118944530, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 591146411845, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10261989185, 15729124673, 19203241505, 22675039009, 27186993713, 32373957953, 36946732353,
  40924177185, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 26752873490, 0,
  36946990098, 40924177170, 45507564562, 0, 0, 0, 17488644515, 0, 26328140195,
  0, 0, 40924176915, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946650708, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946977093, 40926126405, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946977095, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395819640, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43857823625, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1417189937, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938
]⟩

private def group9_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559241231, group9_pathWords3, 3, [0, 1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group9_pathWords3.checked 17901559241231 = true from checked_of_cells (cells := group9_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w1362, some w84, none, none, none, some w208, none, none,
  some w26, some w2, some w1361, some w83, some w422, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w694,
  none, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w202, some w2387, some w1503, none,
  some w1646, some w19320, none, none, some w1478, some w359, some w203, some w2386, some w7358, some w607, some w1621, some w19319,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2339, some w564, some w1274, none, none, none, none, none, none,
  some w1420, some w90, none, some w10366, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, some w7756, none, none,
  some w4962, none, none, none, none, some w244, none, none, none, none, some w2380, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7815
]
private def group9_pathWords4 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 370567389985, 434991899425, 0, 0, 0,
  728118944545, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 517983327250, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 22675039009, 26970006305, 32373957953, 0,
  40924177185, 45507437345, 0, 0, 15729124370, 18916942610, 22675038994, 26970006290, 32373957650,
  36946990098, 40924177170, 45507437330, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 45507416630, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 598312769, 0, 0, 1417189937, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2736867173
]⟩

private def group9_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559247375, group9_pathWords4, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords4.checked 17901559247375 = true from checked_of_cells (cells := group9_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w9324, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, none, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group9_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997844, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group9_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563239063, group9_pathWords5, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords5.checked 17901563239063 = true from checked_of_cells (cells := group9_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, none, some w142,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, some w7429, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7765,
  some w5765, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11061, none, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, some w5512
]
private def group9_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 0, 45507564306, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161197601, 1403619105, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619108, 0, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205365
]⟩

private def group9_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563239191, group9_pathWords6, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords6.checked 17901563239191 = true from checked_of_cells (cells := group9_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w246, some w85, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w11612, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w7763,
  none, none, none, none, some w772, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group9_pathWords7 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45502321719, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1129740321, 0, 0, 0,
  0, 2557891361, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group9_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563300663, group9_pathWords7, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords7.checked 17901563300663 = true from checked_of_cells (cells := group9_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w85, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7785, none, none, some w17932, none, none, none, none,
  none, none, none, none, none, some w12723
]
private def group9_pathWords8 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015442006, 0, 0, 2843886902, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843886903
]⟩

private def group9_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563302711, group9_pathWords8, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords8.checked 17901563302711 = true from checked_of_cells (cells := group9_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1447, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  some w5768, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group9_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 1446680609, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group9_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563304599, group9_pathWords9, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group9_pathWords9.checked 17901563304599 = true from checked_of_cells (cells := group9_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5768, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w23803, none, none, none, some w3520, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446680609, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1672053317, 0, 0, 0, 2844222005, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563304727, group9_pathWords10, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords10.checked 17901563304727 = true from checked_of_cells (cells := group9_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w8671, some w59, some w107, some w10452, some w1046, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w9466, some w6215, some w705, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w4857, some w2132, some w91,
  none, none, none, none, none, none, none, some w3086, none, some w8757, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, some w4802, some w1695,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3844, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w6139, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1390, none, none, none, none, none, none, none, some w115,
  some w4614, some w4625, none, none, none, none, none, none, none, none, some w1376, some w3413,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, some w2017, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group9_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908013425, 517983327265, 591152960545, 662336448625,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591152621140, 662254921300, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 662254920790, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728035058455, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 40920900930, 45507372354, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946997540, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507224662, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41396027927, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43779511336,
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
  0, 2741441161
]⟩

private def group9_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563337239, group9_pathWords11, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords11.checked 17901563337239 = true from checked_of_cells (cells := group9_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w107, some w485, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w325, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w41, none, none, some w17, some w51, some w15, some w1550, some w1387, some w246, some w85, some w204,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w1196, none, none, none, none,
  none, some w87, some w21, some w1447, some w1182, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w5838,
  some w35, some w11612, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, none, none, none, some w193, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group9_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591152960545, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36947060034, 40926266130, 45507564594, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926057285, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 41390589287, 45502321719, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 0, 0,
  0, 2557891617, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557878580, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group9_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563365943, group9_pathWords12, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords12.checked 17901563365943 = true from checked_of_cells (cells := group9_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1239, some w2993, none, none, none, none,
  none, some w146, some w21, some w1447, some w282, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40922850900, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563366039, group9_pathWords13, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords13.checked 17901563366039 = true from checked_of_cells (cells := group9_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1447, some w282, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, some w6846, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11135
]
private def group9_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 1982372401,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309182503
]⟩

private def group9_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563366167, group9_pathWords14, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords14.checked 17901563366167 = true from checked_of_cells (cells := group9_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w5878, none, none, none, none, none, none, none, some w1355,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w642
]
private def group9_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group9_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563368215, group9_pathWords15, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group9_pathWords15.checked 17901563368215 = true from checked_of_cells (cells := group9_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, some w97, some w62, some w1191, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w6595, none, none, none, none, none, none, some w1454, none, none, some w7024,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w1419, some w10125, some w277, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w343, some w2993, none, none, none, none,
  none, some w146, some w21, some w10245, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w2759, some w9341, some w1487, none, none, none, none, none, none, none, some w376,
  some w2896, none, none, none, none, none, none, none, none, none, some w1376, some w3292,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w6880
]
private def group9_pathWords16 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 728117617990, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 22656747939, 27181681059,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41390601812, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059749, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650438, 40922850630, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209734
]⟩

private def group9_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563372183, group9_pathWords16, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords16.checked 17901563372183 = true from checked_of_cells (cells := group9_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w705, none, none, none, none, none, some w4, some w1244, some w1176,
  some w1101, some w7514, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w483, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w15, none, none, some w246, none, none,
  none, none, none, some w1419, some w10125, some w277, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w11480, some w189, none, none, none, none, none, none,
  some w321, some w23, some w181, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5766, none, some w6846, some w7272, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group9_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146415685, 662249698885, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27181750833, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 22656747939, 27181681059,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40922850885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 40922850390, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416069681, 0, 1982372401,
  2309191201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group9_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563374103, group9_pathWords17, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords17.checked 17901563374103 = true from checked_of_cells (cells := group9_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w823, some w84, some w431, some w9464, some w485, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w62, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w154, none, none, none, none, none, none, none, none, some w260, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w325, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w202, some w2668, some w2751, some w1286,
  some w80, some w1335, none, none, some w3142, some w51, some w203, some w692, some w1387, some w10242, some w85, some w1348,
  none, none, none, none, some w14961, none, some w11344, none, some w2895, some w5300, none, none,
  none, none, some w18168, some w5247, some w18417, some w266, some w5566, some w1196, none, none, none, none,
  none, some w6105, some w27162, some w4358, some w1182, some w919, none, none, none, none, none, none,
  some w18408, none, some w5843, some w8640, none, none, none, none, none, none, none, some w2502,
  some w2024, some w29932, none, none, none, none, none, none, none, none, some w18970, some w1769,
  none, none, none, none, none, none, none, none, none, some w19109, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2110,
  none, none, none, none, some w4754, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3380, some w2875,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group9_pathWords18 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 591150741025, 662303045665,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 662249698900, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 0, 0, 662249698390, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728031774055, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 22675039009, 27182929953, 32373954081, 36946859553,
  40926266145, 45507433249, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 32373949794,
  36946921314, 40926266130, 45507433234, 0, 0, 0, 0, 22672476579, 0,
  31228856739, 0, 40924176915, 45507434019, 0, 0, 0, 0, 22457886324,
  26327292020, 31717958484, 36946650708, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 26368116549, 31717958469, 36946732869, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 31226239014, 0, 40924164390, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 45502321479, 0,
  0, 0, 0, 0, 0, 0, 0, 41394927144, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843543689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1200202529, 0, 0, 0,
  0, 2557760289, 2844214049, 0, 0, 0, 0, 0, 0,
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

private def group9_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563431719, group9_pathWords18, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords18.checked 17901563431719 = true from checked_of_cells (cells := group9_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w143, some w1125, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, some w745, none, none, none, none, none, some w1369,
  some w30381, some w6543, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, some w62, some w2134, none, none, none, none, none, some w4, some w211, some w3310,
  some w1101, some w15764, none, none, none, none, none, none, some w5, some w3001, some w2132, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w3978, some w8552,
  some w79, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w6930, some w1694, none,
  none, none, none, some w14936, some w10126, some w26651, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, some w3549, none, none, none, none,
  none, some w87, some w21, some w7927, some w5570, some w1241, none, none, none, none, none, none,
  some w321, some w18729, some w15329, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w15328, some w3413,
  none, none, none, none, none, none, none, none, none, some w13170, none, none,
  none, none, none, none, none, none, none, none, none, none, some w7762, none,
  none, some w149, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17354, none, none,
  none, some w6085, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12736
]
private def group9_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 591147587185, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 591146739010,
  0, 0, 0, 0, 0, 298082011555, 370559584675, 434984094115, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 662249698900, 728033752660, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 662249698885, 728033752645, 0, 0, 0, 0,
  0, 0, 517982987350, 591147398230, 662254920790, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31745153585, 36946724465,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36946671170, 41390925122, 0, 0, 0, 0, 18909137315, 22667233699, 26962200995,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 45502002772, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41390932549, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946712390, 41390932550, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390924840, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779506825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983069729, 0, 0, 1737073441, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1699185171, 0, 0, 0, 2844213779, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844201542
]⟩

private def group9_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563470359, group9_pathWords19, 3, [0, 2, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords19.checked 17901563470359 = true from checked_of_cells (cells := group9_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1362, some w84, some w143, some w107, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w705, none, none, none, none, none, some w4, some w1244, some w252,
  some w1101, some w7514, none, none, none, none, none, none, some w5, none, some w260, some w91,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w11244, some w599, some w340, some w202, some w2387, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w246, none, none,
  none, none, none, none, some w2074, none, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w11480, some w189, none, none, none, none, none, none,
  some w321, some w23, some w7404, some w1487, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w1376, some w1769,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w14516, none, some w9992, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139, some w631, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group9_pathWords20 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 591146411845, 662249698885, 728117618245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10275559985, 15729124385, 18916942625, 22675039009, 26970006305, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36947060034, 0, 0, 0, 0, 0, 0, 23207250339, 0,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40922850885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41390606150, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447526961, 0, 1948817969,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group9_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563570711, group9_pathWords20, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords20.checked 17901563570711 = true from checked_of_cells (cells := group9_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, some w143, some w107, none, some w11, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, some w211, some w1176,
  some w1101, some w6595, none, none, none, none, none, none, some w5, some w905, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w202, some w2387, some w3978, some w2814,
  some w418, some w41, none, none, some w17, some w359, some w203, some w2386, none, some w246, none, none,
  none, none, none, some w1419, some w2074, some w10139, some w248, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2399, none, none, none, none,
  none, some w87, some w21, some w2677, some w2545, some w189, none, none, none, none, none, none,
  some w321, some w10234, some w7404, some w1487, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w9992, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w4968, some w4974, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group9_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591146415685, 662249698885, 728031786565, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 22675039009, 26970006305, 31745153585, 36947059745,
  41397146657, 45507564577, 0, 0, 15729124674, 18916942610, 22675038994, 26970006290, 0,
  36947060034, 0, 0, 0, 0, 0, 18630216099, 23207250339, 27186596259,
  31763630499, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45502133844, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946736709, 41390601797, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650950, 41390606150, 45507351110, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1948817969,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334, 2309165638, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group9_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563634199, group9_pathWords21, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords21.checked 17901563634199 = true from checked_of_cells (cells := group9_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w143, none, some w1561, some w11, none, none,
  none, some w2, none, some w661, none, none, some w1396, none, none, none, none, some w1026,
  none, none, some w1528, none, none, some w0, none, none, none, none, some w7, some w344,
  some w15575, none, some w2920, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w15688, none,
  none, none, none, none, none, none, none, some w6, some w3322, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, some w139, some w14, some w483, some w1690, none,
  some w79, some w41, none, none, some w436, some w51, some w15, none, some w8505, none, some w4613, some w1132,
  none, none, none, none, none, some w2167, some w2255, none, some w16, some w1251, none, none,
  none, none, some w73, some w22, some w895, none, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w479, some w23, some w4176, some w2219, none, none, none, none, none, none, none, some w662,
  some w15335, some w2605, none, none, none, none, none, none, none, none, some w711, some w37,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w2431, some w12722,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6071, some w9183, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25110
]
private def group9_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508218087985, 0, 662268372865,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  662255920450, 0, 0, 0, 0, 283826948515, 0, 0, 508217624995,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508174115620, 0, 662252714020, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662268352630, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662255584615, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 18630613553, 23211909921, 27181750833, 32373941329, 0,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31760882226,
  0, 41390794626, 45507563826, 0, 0, 0, 0, 0, 27181287843,
  31760484771, 0, 40926265875, 45507563811, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 0, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390974038, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41392018791, 45502109031, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557890852, 2843881812, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586973543, 2843874663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737066377
]⟩

private def group9_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901565264471, group9_pathWords22, 3, [3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group9_pathWords22.checked 17901565264471 = true from checked_of_cells (cells := group9_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w1199, some w85, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w5838,
  some w170, some w13246, none, none, none, none, none, none, none, none, some w7958, some w37,
  none, none, none, none, none, none, none, none, none, some w7978, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w12724, none, none, none, none,
  none, none, none, none, none, some w11227
]
private def group9_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 40853718375, 45503239719, 0,
  0, 0, 0, 0, 0, 0, 0, 41393939064, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827734409, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2843956262, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843956263
]⟩

private def group9_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567429431, group9_pathWords23, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords23.checked 17901567429431 = true from checked_of_cells (cells := group9_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w1199, some w85, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w5878, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w2329, none, none, none, none,
  none, none, none, none, none, some w11227
]
private def group9_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36946859634, 40926266130, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843956263
]⟩

private def group9_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567431479, group9_pathWords24, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords24.checked 17901567431479 = true from checked_of_cells (cells := group9_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1673, some w188,
  some w1727, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w9324, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25694
]
private def group9_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997844, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843960615
]⟩

private def group9_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567433367, group9_pathWords25, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group9_pathWords25.checked 17901567433367 = true from checked_of_cells (cells := group9_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w1423, some w5878, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11227
]
private def group9_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41398248534, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843956263
]⟩

private def group9_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567433495, group9_pathWords26, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group9_pathWords26.checked 17901567433495 = true from checked_of_cells (cells := group9_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w9465, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w4015,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w7470, some w9486, some w2706, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, some w3442, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w10478, none, none,
  none, none, none, none, none, none, some w5087, none, none, none, none, none,
  none, none, none, none, none, some w5092, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, none, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w1967, some w1741, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w3844, some w3409, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w1355,
  some w13091, some w4182, none, none, none, none, none, none, none, none, some w1449, some w6175,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25177
]
private def group9_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 591151841905, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 297998453155, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146722900, 662371903060, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728053924375, 0, 0,
  0, 0, 0, 0, 0, 0, 662336446840, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778499465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 0, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18625300899, 22583675299, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946997540, 40920884820, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40859157015, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43861156216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741114761
]⟩

private def group9_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567466007, group9_pathWords27, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords27.checked 17901567466007 = true from checked_of_cells (cells := group9_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w431, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, some w281, some w1286,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w1387, some w246, some w85, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w2532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326, none, none, some w2874, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group9_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983196705, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 32373953569, 36946859553,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373949794,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844210209, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046, 0, 0, 2844209446, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group9_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567494967, group9_pathWords28, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords28.checked 17901567494967 = true from checked_of_cells (cells := group9_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, some w3333, none, none,
  some w26, some w2, none, some w600, some w422, some w473, some w354, some w3452, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w6985,
  some w2692, some w2459, some w2842, some w10480, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1673, some w1586,
  some w1727, some w15498, none, none, some w436, some w51, some w15, some w3274, some w3836, some w607, some w4804, some w3072,
  none, none, none, some w4985, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w7356, some w3996, some w11481, some w546, none, none, none, none,
  none, some w400, some w86, none, some w564, some w2766, none, none, none, none, none, none,
  some w479, some w90, some w761, some w3416, none, none, none, none, none, none, none, some w662,
  some w657, some w3175, none, none, none, none, none, none, none, none, some w711, some w114,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w8403, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w6850, none, none, some w6878, none, none, none, none,
  none, none, none, none, none, some w14838
]
private def group9_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 517983327250, 591152960530,
  662372242450, 728117957650, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690801940,
  517983326740, 591152960020, 662372241940, 728117957140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373957921, 36947060001,
  41398265121, 45507372321, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373957906,
  36946990098, 40923190290, 45503370258, 0, 0, 0, 17538976163, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941524, 36946989588, 40923189780, 45507555860, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 40926126405, 45507555861, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 40922911830, 45507354966, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 40854701415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2016826386, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371094, 0, 0, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843940199
]⟩

private def group9_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567496911, group9_pathWords29, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group9_pathWords29.checked 17901567496911 = true from checked_of_cells (cells := group9_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w100, some w59, some w107, some w38, some w542, none, none,
  some w26, some w2, some w285, some w477, some w422, some w473, some w354, some w2472, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w1249, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, some w607, some w3410, some w142,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w8403, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5773, none, none, some w3966, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group9_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517983327250, 591152960530,
  662372242450, 728120906770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175105, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  36946990098, 40926139410, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  2016826386, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 0, 0, 2843939926, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group9_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567496991, group9_pathWords30, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords30.checked 17901567496991 = true from checked_of_cells (cells := group9_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w100, some w59, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, some w448, some w281, some w188,
  some w80, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w85, some w142,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3513, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w351
]
private def group9_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 444690813985, 517983327265, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 27793175585, 32373953569, 36946990113,
  40926266145, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 40926266130, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2023371809,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2735883623
]⟩

private def group9_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567497015, group9_pathWords31, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group9_pathWords31.checked 17901567497015 = true from checked_of_cells (cells := group9_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w1673, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w1994, some w319, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, some w1447, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group9_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32373957921, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 18562386339, 22588918179, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group9_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567498903, group9_pathWords32, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords32.checked 17901567498903 = true from checked_of_cells (cells := group9_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w14, none, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2285
]
private def group9_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 23211909921, 0, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939431
]⟩

private def group9_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567499031, group9_pathWords33, 3, [0, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group9_pathWords33.checked 17901567499031 = true from checked_of_cells (cells := group9_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, none, some w1586,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w1967, some w319, some w277, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 0, 36947060001,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18625300899, 22588918179, 27181681059,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567560343, group9_pathWords34, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords34.checked 17901567560343 = true from checked_of_cells (cells := group9_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w636, some w422, some w473, some w354, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w790, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w2698, some w2185, some w457,
  none, none, none, none, none, none, none, some w2094, none, some w6598, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1902,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, none, some w607, some w85, some w8643,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w3163, some w1403, some w546, none, none, none, none,
  none, some w239, some w86, some w4166, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w13258, none, none, none, none, none, none, none, some w268,
  some w8571, some w1357, none, none, none, none, none, none, none, none, some w337, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w14697, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17664, some w2329, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10066
]
private def group9_pathWords35 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 434886056050, 517983327250, 591152960530,
  662372242450, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 662371963990, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 728053924135, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36947060033,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 0,
  36946990098, 40926266130, 45507556370, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946997780, 40921806420, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45507286070, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40859156775, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557883410, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557613110, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2738956169
]⟩

private def group9_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567562287, group9_pathWords35, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group9_pathWords35.checked 17901567562287 = true from checked_of_cells (cells := group9_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w5878, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w2329, none, none, none, none,
  none, none, none, none, none, some w11227
]
private def group9_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507298614, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843956263
]⟩

private def group9_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567562519, group9_pathWords36, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group9_pathWords36.checked 17901567562519 = true from checked_of_cells (cells := group9_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w2305, none, some w3, none, none, none, some w499, none, some w2707, none, none,
  some w26, some w2, some w730, some w636, some w422, some w473, some w354, some w3452, none, none, none, some w1952,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  some w401, some w10436, some w10453, some w3741, none, none, none, none, none, some w31, none, some w2264,
  none, some w374, none, none, none, none, none, none, some w34, some w2698, some w2185, some w457,
  none, none, none, none, none, none, none, some w2094, none, some w6598, none, none,
  none, none, none, none, none, none, some w2268, none, none, none, none, none,
  none, none, none, none, none, some w2269, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w1503, some w1902,
  some w5028, some w11625, none, none, none, some w1540, some w15, none, none, some w607, some w4804, some w3072,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w3163, some w6491, some w546, none, none, none, none,
  none, some w239, some w86, some w4166, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w8571, some w1357, none, none, none, none, none, none, none, none, some w337, some w3173,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w5779, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w8431, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17803
]
private def group9_pathWords37 : PathTable 10 := ⟨#[
  0, 169812911425, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  728116716865, 0, 0, 251665994770, 298089816850, 361154255410, 434886056050, 517983327250, 591152960530,
  662372242450, 728117957650, 0, 0, 0, 297982724515, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591152682580, 662371964500, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 591151964485, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 591152682070, 662371963990, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591151841575, 0, 728053924135, 0, 0,
  0, 0, 0, 0, 0, 0, 662336443000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701778438025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 32373957953, 36947060033,
  40921949505, 45507372353, 0, 0, 0, 17556871730, 23211909906, 0, 0,
  36946990098, 40923190290, 45503370258, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946997780, 40922912340, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947042629, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40859156775, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43861152376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2553697298, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882900, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741053321
]⟩

private def group9_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567563279, group9_pathWords37, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords37.checked 17901567563279 = true from checked_of_cells (cells := group9_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w823, some w84, some w431, some w9464, some w2467, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, none, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w154, none, none, none, none, none, none, none, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w202, some w2075, some w2751, some w1286,
  some w80, some w1335, none, none, some w3142, some w51, some w203, some w692, some w1387, some w10242, some w85, some w1348,
  none, none, none, none, none, none, none, none, some w2895, some w5300, none, none,
  none, none, some w7313, some w5247, some w582, some w266, some w5566, some w1196, none, none, none, none,
  none, some w6105, some w3984, some w4358, some w1182, some w919, none, none, none, none, none, none,
  none, none, some w5843, some w8640, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w14512, none, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w2875,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group9_pathWords38 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 361760323105, 434991899425, 517983196705, 591150741025, 662372111905,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 0, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 22675039009, 27186993713, 32373954081, 36946859553,
  40926266145, 45507433249, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 32373949794,
  36946921314, 40926266130, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23122843764,
  26327292020, 32373941844, 36946650708, 40926057300, 45507551540, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36946732869, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 0, 0, 40924164390, 45507424550, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1412986401, 0, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222004, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group9_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567626023, group9_pathWords38, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords38.checked 17901567626023 = true from checked_of_cells (cells := group9_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w84, none, some w1189, some w38, some w13, none, none,
  none, some w2, none, some w83, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w448, some w281, some w8555,
  some w80, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, some w85, some w1348,
  none, none, none, none, none, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1692, some w2392, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1195, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w7776, some w1703, none, none, none, some w1944, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group9_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434991899425, 0, 591150871585, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27793175585, 32373953569, 36946921249,
  40926266145, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 40926266130, 45507433234, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 40853718885, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450718241, 1699185441, 0,
  0, 0, 2844214049, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group9_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567689527, group9_pathWords39, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords39.checked 17901567689527 = true from checked_of_cells (cells := group9_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1189, some w38, some w5920, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, some w905, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w1688, some w281, some w8555,
  some w8570, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, some w267, some w1348,
  none, none, none, some w1967, some w3056, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w9226, some w21, some w1692, some w1577, some w1675, none, none, none, none, none, none,
  some w1283, some w13040, some w5843, some w6969, none, none, none, none, none, none, none, some w10243,
  some w4600, some w15484, none, none, none, none, none, none, none, none, some w10298, some w1769,
  none, none, none, none, none, none, none, none, none, some w10334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w1703, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12509, none, none, none, some w5512, none, none,
  none, none, none, none, none, none, none, some w12724
]
private def group9_pathWords40 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591150871585, 662372242465,
  728052954145, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27173422881, 32373953569, 36946921249,
  40858186785, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 41398265154, 45507433234, 0, 0, 0, 18625300899, 23123691939, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36946650949, 41398264389, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36946921254, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946928199, 40853726535, 45503308359, 0,
  0, 0, 0, 0, 0, 0, 0, 41395037304, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845306249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1699185441, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1652070965, 0, 0, 0, 2844205365, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843956262
]⟩

private def group9_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567691543, group9_pathWords40, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords40.checked 17901567691543 = true from checked_of_cells (cells := group9_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w915, some w84, some w59, some w107, some w38, some w208, none, none,
  none, some w2, none, some w83, none, none, none, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14941, some w202, some w3389, none, some w188,
  some w1646, some w1404, none, none, some w17, some w51, some w203, some w692, some w254, some w246, some w1621, some w3692,
  none, none, none, none, some w3056, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w1923, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12490, some w1703, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords41 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 370350257185, 434991899425, 517983327265, 591152960545, 662372242465,
  728118944545, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19203241505, 22675039009, 26752873505, 0, 36946990113,
  40924177185, 45503370273, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 32373957954,
  36947060034, 40924177170, 45507434034, 0, 0, 0, 0, 23123691939, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1446540321, 1699185441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567760919, group9_pathWords41, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group9_pathWords41.checked 17901567760919 = true from checked_of_cells (cells := group9_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1362, some w84, none, some w107, some w38, some w750, none, none,
  some w26, some w2, some w1361, some w83, none, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, some w833, some w694,
  none, some w5634, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, none, none, some w202, some w2387, none, none,
  none, some w283, none, none, none, none, some w203, some w2386, none, none, none, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w239, none, none, none, some w739, none, none, none, none, none, none,
  none, none, none, some w8639, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, none,
  some w7255, some w1703, none, none, none, some w545, none, none, none, none, some w11071, some w6390,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w7261, none, none, none, some w2069, none, none,
  none, none, none, none, none, none, none, some w17937
]
private def group9_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 370567389985, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 370567389970, 434991899410, 0, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591147386725, 0, 728117679205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 0, 0, 22675039009, 26970006305, 0, 0,
  0, 43896951841, 0, 0, 0, 0, 22675038994, 26970006290, 0,
  0, 0, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 0, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507354950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 0, 1447527201, 1699185441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 1447527186, 1699185426,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 0, 0, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843943238
]⟩

private def group9_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567762975, group9_pathWords42, 2, [0, 1, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords42.checked 17901567762975 = true from checked_of_cells (cells := group9_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1310, some w202, some w6106, none, none,
  some w1482, some w283, none, none, some w17, some w51, some w203, some w692, none, some w246, some w267, some w2221,
  none, none, none, some w1967, some w3056, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w2220, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12488, some w1703, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group9_pathWords43 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17825307185, 22675039009, 26381687345, 0, 0,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18625300899, 23123691939, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1445230641, 1699185441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group9_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567822359, group9_pathWords43, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group9_pathWords43.checked 17901567822359 = true from checked_of_cells (cells := group9_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, none, some w38, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w3884, some w667, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, some w31666, none, some w32935,
  none, none, none, none, none, none, none, some w2914, none, some w32934, none, none,
  none, none, none, none, none, none, some w2921, none, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w302, none, none,
  none, some w973, none, none, none, some w273, none, some w303, none, none, none, some w993,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w22, none, none, none, some w4178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w29951, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1812, none, some w295,
  none, some w149, none, none, none, some w2487, none, none, none, some w1498, none, some w312,
  none, none, none, some w25689, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w14777,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6878
]
private def group9_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 591149536630, 0, 728051619190, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 728051619175, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27238441761, 0, 0,
  0, 45507494689, 0, 0, 0, 18648507154, 0, 27238441746, 0,
  0, 0, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793174820, 0, 0, 0, 43896951076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45503226198, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609646641, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2743555105, 0, 0, 0, 1164411666, 0, 1737073426,
  0, 0, 0, 2843952402, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2743554340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843943254
]⟩

private def group9_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567885943, group9_pathWords44, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords44.checked 17901567885943 = true from checked_of_cells (cells := group9_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w5559,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w1199, some w85, some w993,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w1585, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, some w284, none, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3055
]
private def group9_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946859809,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36946859634, 40926266130, 45507494674, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205910
]⟩

private def group9_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567951671, group9_pathWords45, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords45.checked 17901567951671 = true from checked_of_cells (cells := group9_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, none, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w1575,
  some w2343, some w141, none, none, some w17, some w273, some w15, some w303, none, none, some w267, some w142,
  none, none, none, some w522, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1585, some w162, some w1626, none, none, none, none,
  none, some w146, some w21, some w284, none, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group9_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36946929441,
  41398260769, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946929444, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group9_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567951767, group9_pathWords46, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords46.checked 17901567951767 = true from checked_of_cells (cells := group9_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w1606, none, some w107, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w80, some w973, none, none, some w17, some w273, some w15, some w303, none, some w246, some w85, some w993,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group9_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 435815068705, 0, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  40926266145, 45507494689, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 40926266130, 45507494674, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group9_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901568017207, group9_pathWords47, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group9_pathWords47.checked 17901568017207 = true from checked_of_cells (cells := group9_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w2212,
  some w1482, some w283, none, none, some w17, some w273, some w15, some w303, none, some w246, some w267, some w2221,
  none, none, none, some w522, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group9_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36947055649,
  40860275745, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 17807411619, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group9_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901568082583, group9_pathWords48, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords48.checked 17901568082583 = true from checked_of_cells (cells := group9_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w202, some w302, none, some w2212,
  some w1482, some w283, none, none, some w17, some w273, some w203, some w303, none, some w246, some w267, some w2221,
  none, none, none, none, none, some w277, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w1766, some w1951, none, none, none, none,
  none, some w87, some w21, some w1692, some w2392, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1703, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group9_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 22675039009, 27238441761, 0, 36947055649,
  40860275745, 43896951841, 0, 0, 15729124674, 18648507154, 22675038994, 27238441746, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 0, 0, 27181681059,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 40853730900, 45503116884, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 40853718885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1699185441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group9_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901568344599, group9_pathWords49, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords49.checked 17901568344599 = true from checked_of_cells (cells := group9_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w1972, some w281, none,
  some w1727, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group9_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27793175841, 32373953569, 0,
  41398265121, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group9_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571558295, group9_pathWords50, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords50.checked 17901571558295 = true from checked_of_cells (cells := group9_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w1972, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, none, some w162, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w7429, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group9_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27793175841, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45502190439, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group9_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571560343, group9_pathWords51, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group9_pathWords51.checked 17901571560343 = true from checked_of_cells (cells := group9_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w1727, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w1994, some w319, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w266, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, none, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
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
private def group9_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18562386339, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946650708, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group9_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571562135, group9_pathWords52, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords52.checked 17901571562135 = true from checked_of_cells (cells := group9_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, none, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, none, some w267, some w142,
  none, none, none, none, some w319, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group9_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 0, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  0, 41398265154, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2844222241, 0, 0, 0, 0, 0, 0,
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

private def group9_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571562263, group9_pathWords53, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group9_pathWords53.checked 17901571562263 = true from checked_of_cells (cells := group9_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1443, some w14, some w1972, some w281, some w1575,
  some w1727, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w11192
]
private def group9_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18583488289, 23211909921, 27793175841, 32373953569, 36946929441,
  41398265121, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740351625
]⟩

private def group9_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571621783, group9_pathWords54, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 37
  validPaths := (show group9_pathWords54.checked 17901571621783 = true from checked_of_cells (cells := group9_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, some w431, some w721, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, some w758,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1501, some w14, some w448, none, some w1286,
  some w80, some w283, none, none, some w17, some w51, some w15, some w1550, some w1387, some w1199, some w85, some w204,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w7959, some w1196, none, none, none, none,
  none, some w87, some w21, some w284, some w1577, some w1100, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w5838,
  some w170, some w13246, none, none, none, none, none, none, none, none, some w6157, some w37,
  none, none, none, none, none, none, none, none, none, some w6962, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w3817,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5503
]
private def group9_pathWords55 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 517983196705, 591149754145, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728116573270, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162939425, 23211909921, 27793175585, 0, 36946859553,
  40926266145, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27182930034, 32373949794,
  36946859634, 40926266130, 45507564594, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41398249044, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41398264389, 45507285829, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946859559, 40853718375, 45503239719, 0,
  0, 0, 0, 0, 0, 0, 0, 41393940264, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827753609, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2844205364, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739233417
]⟩

private def group9_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571623479, group9_pathWords55, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group9_pathWords55.checked 17901571623479 = true from checked_of_cells (cells := group9_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2803, some w14, some w483, some w2598, none,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w1419, some w319, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w1555, some w2220, none, none, none, none,
  none, some w146, some w21, some w284, some w1577, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group9_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18625370673, 23211909921, 27181750833, 31761930801, 0,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630216099, 22588918179, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41398265124, 45503030868, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41398264389, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group9_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571623575, group9_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords56.checked 17901571623575 = true from checked_of_cells (cells := group9_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w1727, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w1419, none, some w277, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w9324, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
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
private def group9_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630216099, 0, 27181681059,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997844, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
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

private def group9_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571625623, group9_pathWords57, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group9_pathWords57.checked 17901571625623 = true from checked_of_cells (cells := group9_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w1125, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w7470, some w9486, some w2706, none, none, none, none, none, some w4, none, some w3085,
  none, some w11778, none, none, none, none, none, none, some w5, some w2263, some w3442, some w789,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2803, some w14, some w483, none, none,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w5840, none,
  none, none, none, some w1419, some w2209, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w3409, some w11614, none, none, none, none,
  none, some w87, some w21, some w3669, some w5572, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w3413,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11167, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12653
]
private def group9_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 591147587185, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146722900, 662371903060, 728115652180, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 728048820805, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18625370673, 23211909921, 27181750833, 0, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 40854054210, 0, 0, 0, 0, 18630216099, 23204104611, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40920884820, 45503051300, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 41398243909, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587390244, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736218761
]⟩

private def group9_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571656215, group9_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords58.checked 17901571656215 = true from checked_of_cells (cells := group9_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w11639, some w182, some w59, some w9465, some w38, some w11, none, none,
  none, some w2, none, none, none, some w745, none, some w3740, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w8026, some w311, some w8075, some w790, none, none, none, none, none, some w4, none, some w3312,
  none, some w18, none, none, none, none, none, none, some w5, some w2263, some w3442, some w789,
  none, none, none, none, none, none, none, some w3086, none, some w10478, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, none, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w4802, none,
  none, none, none, some w1419, some w2209, some w277, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w7334, some w3844, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w3669, some w160, some w1241, none, none, none, none, none, none,
  some w96, some w23, some w1200, some w192, none, none, none, none, none, none, none, some w1355,
  some w13091, some w4182, none, none, none, none, none, none, none, none, some w1449, some w3413,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w2740,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6420
]
private def group9_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361458447985, 434906896945, 517983327265, 591151841905, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728115668290, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  486012499540, 591147398740, 662366680660, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 591151960645, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146722390, 662371902550, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591151841815, 0, 728053924375, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 0, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 40920900930, 0, 0, 0, 0, 18630216099, 23204104611, 27181681059,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 30745966164, 36946997540, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946670149, 40926122565, 45507228229, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40920884310, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40859157015, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557882660, 2844201764, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741441161
]⟩

private def group9_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571658263, group9_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords59.checked 17901571658263 = true from checked_of_cells (cells := group9_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, none, none, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w4625, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w17932, none, none, none, none,
  none, none, none, none, none, some w12723
]
private def group9_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 0, 0, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843886902, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843886903
]⟩

private def group9_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571691287, group9_pathWords60, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group9_pathWords60.checked 17901571691287 = true from checked_of_cells (cells := group9_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, some w730, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w401, none, some w15693, some w3741, none, none, none, none, none, some w31, none, none,
  some w3005, some w19957, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, none, some w1540, some w15, some w1224, none, none, some w1091, some w88,
  none, none, none, some w2534, some w5242, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w2291, some w1109, some w4816, some w19278, none, none, none, none,
  none, some w239, some w86, some w11448, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11089, none, none, some w5780, some w9163, none, none,
  none, none, none, none, none, none, some w24845, some w10099, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w14773
]
private def group9_pathWords61 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 361154255410, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 662356235860, 728117679700, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662272696645, 728034140485, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 0, 17556871730, 23211909906, 27180378498, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 18623924643, 22572140963, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373937748, 36946712148, 41392043540, 45502133780, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36947059013, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736585541, 0, 0, 2557681989, 2742559045, 0, 0,
  0, 0, 0, 0, 0, 0, 2587329046, 2844209686, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742424201
]⟩

private def group9_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563299343, group9_pathWords61, 3, [4, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 48
  validPaths := (show group9_pathWords61.checked 17901563299343 = true from checked_of_cells (cells := group9_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w8671, some w143, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, some w745, none, some w4213, none, none, none, some w1369,
  none, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w9466, some w9486, some w705, none, none, none, none, none, some w4, none, some w3085,
  none, some w11778, none, none, none, none, none, none, some w5, some w4857, some w3442, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w1987, none, none, none, none, none,
  none, none, none, none, none, some w2053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2803, some w14, some w483, none, none,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w5840, some w2221,
  none, none, none, none, some w2209, none, some w248, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w4795, some w1239, some w11614, none, none, none, none,
  none, some w87, some w21, some w6139, some w5572, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w1376, some w3413,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11167, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12653
]
private def group9_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434908013425, 508218087985, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 591146739010,
  0, 728048821570, 0, 0, 0, 298082011555, 0, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591152621140, 662371903060, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146738245, 0, 728048820805, 0, 0, 0, 0,
  0, 0, 517982987350, 591152620630, 662371902550, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662254801960, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700472181385,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18625370673, 23211909921, 27181750833, 0, 0,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 40854054210, 45503440194, 0, 0, 0, 0, 23204104611, 0,
  31763630499, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946671140, 40922850900, 45503051300, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947038789, 41398243909, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43779511336,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587390244, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736218761
]⟩

private def group9_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901571721751, group9_pathWords62, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group9_pathWords62.checked 17901571721751 = true from checked_of_cells (cells := group9_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group9_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, none,
  some w2343, some w141, none, none, some w17, some w273, some w15, some w303, none, none, some w267, some w142,
  none, none, none, some w522, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, none, some w162, some w1626, none, none, none, none,
  none, some w146, some w21, none, some w282, none, none, none, none, none, none, none,
  some w159, some w23, some w2025, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w3819,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group9_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 0,
  41398260769, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 17807411619, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2844218148, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group9_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901572080535, group9_pathWords63, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group9_pathWords63.checked 17901572080535 = true from checked_of_cells (cells := group9_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch89 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group9_seed0, group9_seed1, group9_seed2, group9_seed3, group9_seed4, group9_seed5, group9_seed6, group9_seed7, group9_seed8, group9_seed9, group9_seed10, group9_seed11, group9_seed12, group9_seed13, group9_seed14, group9_seed15, group9_seed16, group9_seed17, group9_seed18, group9_seed19, group9_seed20, group9_seed21, group9_seed22, group9_seed23, group9_seed24, group9_seed25, group9_seed26, group9_seed27, group9_seed28, group9_seed29, group9_seed30, group9_seed31, group9_seed32, group9_seed33, group9_seed34, group9_seed35, group9_seed36, group9_seed37, group9_seed38, group9_seed39, group9_seed40, group9_seed41, group9_seed42, group9_seed43, group9_seed44, group9_seed45, group9_seed46, group9_seed47, group9_seed48, group9_seed49, group9_seed50, group9_seed51, group9_seed52, group9_seed53, group9_seed54, group9_seed55, group9_seed56, group9_seed57, group9_seed58, group9_seed59, group9_seed60, group9_seed61, group9_seed62, group9_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group10_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w4339, none,
  some w2343, some w283, none, none, some w17, some w273, some w15, some w303, none, none, some w267, none,
  none, none, none, some w1419, none, some w1869, some w248, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w407, some w1555, some w1951, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w286,
  some w170, some w1486, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group10_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31476718129, 0,
  41398260769, 43896951841, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 41398265154, 0, 0, 0, 0, 18630216099, 0, 27737098659,
  31763630499, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946736724, 41398265124, 45503116884, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 40853718375, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group10_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901572145815, group10_pathWords0, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords0.checked 17901572145815 = true from checked_of_cells (cells := group10_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w132, none, some w19816, some w3333, none, none,
  some w26, some w2, none, some w600, some w131, none, some w13423, some w50, none, none, none, some w476,
  none, none, some w11685, none, none, some w56, none, none, none, none, some w27, some w109,
  some w2692, none, some w3439, some w580, none, none, none, none, none, some w31, some w30879, none,
  some w32168, some w374, none, none, none, none, none, none, some w34, none, some w3198, none,
  none, none, none, none, none, none, none, some w39, some w32157, some w19966, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w352, none, some w1116, some w546, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18859, some w11618, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w29326, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, some w8431, some w4762,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w12604, some w14841, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group10_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 508224447265, 0, 662338815265,
  728120894785, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508224447250, 0,
  662251796050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508183218595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 662249498500, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 507789197605, 0, 662338814245, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662336312455, 728069444455, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373936724, 0, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40874677095, 45504078695, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861021833, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2557882900, 2844222228, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2554405735, 2844005223,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group10_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575754383, group10_pathWords1, 2, [3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords1.checked 17901575754383 = true from checked_of_cells (cells := group10_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w19395, some w30577, some w132, none, some w19801, some w4440, none, none,
  some w6534, some w2, some w19394, some w19470, some w131, none, some w19792, some w7022, none, none, none, some w4015,
  none, none, some w19525, none, none, some w3330, none, none, none, none, some w8008, none,
  some w72, some w7470, none, some w2706, none, none, none, none, none, some w8016, some w2455, none,
  some w2226, none, none, none, none, none, none, none, some w8027, none, some w5909, none,
  none, none, none, none, none, none, none, none, some w2464, some w19969, none, none,
  none, none, none, none, none, none, some w32086, none, none, none, none, none,
  none, none, none, none, none, some w32500, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3386, some w139, none, none, some w1344, none,
  none, some w4830, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1967, none, none, some w15064, none, none, some w3298, none, none,
  none, none, none, none, some w582, none, none, some w6187, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w19289, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, some w23588,
  none, none, some w9124, none, none, some w12727, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, some w24101, none,
  none, some w2115, none, none, none, none, none, none, some w23946, none, none, some w25066,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w25705
]
private def group10_pathWords2 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 363086423665, 435009761905, 508224447265, 0, 662270462065,
  728069730865, 0, 0, 251662788370, 298089816850, 363086419810, 435009761650, 508224447250, 0,
  662254929250, 728069730610, 0, 0, 0, 297998453155, 0, 0, 485974378915,
  0, 0, 728069730835, 0, 0, 0, 0, 371281078660, 0,
  517982987860, 591146722900, 0, 728115652180, 0, 0, 0, 0, 0,
  442939119685, 507363629125, 0, 662249568325, 0, 0, 0, 0, 0,
  0, 0, 489956148310, 0, 662265365590, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 662249559175, 728069710615, 0, 0,
  0, 0, 0, 0, 0, 0, 662254544200, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700468057225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728924193, 18630613553, 0, 0, 31764027953, 0,
  0, 45504358177, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 18625300899, 0, 0,
  30707845539, 0, 0, 45504356883, 0, 0, 0, 0, 0,
  0, 32373941844, 0, 0, 45507225172, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45504356887, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 1218065009, 0, 0, 2017813041,
  0, 0, 2844022305, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 2017813011, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 1913891204, 0, 0, 2736203348, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2844022311
]⟩

private def group10_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575850503, group10_pathWords2, 2, [0, 2, 3, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords2.checked 17901575850503 = true from checked_of_cells (cells := group10_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19485, some w132, none, some w13428, some w1516, none, none,
  some w26, some w2, some w6190, some w600, some w131, some w473, some w13423, some w1515, none, none, none, some w476,
  none, none, some w11685, none, none, some w56, none, none, none, none, some w27, some w109,
  some w3186, some w2459, some w3439, some w580, none, none, none, none, none, some w30659, none, none,
  some w650, some w13489, none, none, none, none, none, none, some w30833, none, some w32179, some w457,
  none, none, none, none, none, none, none, some w39, none, some w15772, none, none,
  none, none, none, none, none, none, some w32173, none, none, none, none, none,
  none, none, none, none, none, some w32598, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, some w5035, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w761, some w1003, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, some w3132, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w10033, some w17939, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group10_pathWords3 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 443364689185, 508224447265, 0, 662269491265,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 444690797650, 508224447250, 591152960530,
  662251796050, 728069731090, 0, 0, 0, 279800416675, 0, 0, 508183218595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508183161220, 591152960020, 662249498500, 728121025300, 0, 0, 0, 0, 0,
  443364688165, 0, 0, 662265169765, 728065259365, 0, 0, 0, 0,
  0, 0, 496765243990, 0, 662356365910, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728065320295, 0, 0,
  0, 0, 0, 0, 0, 0, 662354338120, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064759945,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 41397146132, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40922911830, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 2557891092, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2557678166, 2844004950, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group10_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575881359, group10_pathWords3, 2, [3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords3.checked 17901575881359 = true from checked_of_cells (cells := group10_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w1189, some w2466, some w13491, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w13490, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  some w196, some w18, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w281, some w188,
  some w13095, some w1335, none, none, some w17, some w51, some w203, some w258, some w708, some w2340, some w13094, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1066, some w160, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w1923, none, none, none, none, none, none, none, some w115,
  some w2984, some w1796, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w3952, none, none, none, some w4754, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12617, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17801
]
private def group10_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591150871585, 662320940065,
  728071820065, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728071820050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 32373953569, 36946990113,
  40877052705, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36946929474, 40877052690, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40926122565, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418158881, 0, 0,
  0, 2557760289, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557747509, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740352137
]⟩

private def group10_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576016663, group10_pathWords4, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group10_pathWords4.checked 17901576016663 = true from checked_of_cells (cells := group10_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w1370, some w132, some w1125, none, some w11, none, none,
  some w6534, some w2, some w136, none, some w131, some w745, none, some w7022, none, none, none, none,
  some w13297, some w859, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w311, none, none, none, none, none, none, none, some w4, some w211, some w3310,
  some w19795, some w9507, none, none, none, none, none, none, some w5, none, some w5909, some w789,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w5358, none, none, none, none, none,
  none, none, none, none, none, some w5369, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w2440, some w245, some w2670, some w8552,
  some w79, some w41, none, none, some w18070, some w359, some w2536, some w258, some w2669, some w6930, some w9338, some w9406,
  none, none, none, none, some w1741, some w18309, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w1820, some w928, none, none, none, none, none,
  none, some w87, some w21, some w7927, some w6501, some w1241, none, none, none, none, none, none,
  some w321, some w23, some w18958, some w5596, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w11514, some w5861,
  none, none, none, none, none, none, none, none, none, some w9378, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2065, none,
  none, some w24213, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group10_pathWords5 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 434902833265, 508224447265, 591147587185, 0,
  728121033265, 0, 0, 251662788370, 298089816850, 362514326290, 0, 508224447250, 591146739010,
  0, 728069730610, 0, 0, 0, 0, 371265407395, 434900535715, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591147398740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 591147398725, 662265365605, 728115651685, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265365590, 728115651670, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265357640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700641072265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23161578273, 27188110113, 31751512865, 36946724465,
  40926265905, 45507564577, 0, 0, 15728928530, 18916942610, 23161578258, 27188110098, 31751512850,
  36946671170, 40874963250, 45504358162, 0, 0, 0, 0, 22583675299, 27668023715,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946671188, 41391584852, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946671173, 41391584837, 45507228229, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 41391585350, 45507228230, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390925128, 43790067016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43779511433, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418306322, 0,
  0, 2220257586, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group10_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575791127, group10_pathWords5, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords5.checked 17901575791127 = true from checked_of_cells (cells := group10_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w107, some w2466, some w13491, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w13490, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  some w196, some w1937, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w281, none,
  some w13095, some w1335, none, none, some w17, some w51, some w203, some w258, some w708, some w246, some w13094, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w3408, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1702, none, none, none, some w4754, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12617, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group10_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591152960545, 662320940065,
  728071820065, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728071820050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728066242405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 32373953569, 0,
  40877052705, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36947060034, 40877052690, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40871475045, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1418306337, 0, 0,
  0, 2557760289, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557747509, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group10_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576143639, group10_pathWords6, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group10_pathWords6.checked 17901576143639 = true from checked_of_cells (cells := group10_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w1591, some w132, none, none, none, none, none,
  some w26, some w2, none, some w1590, some w131, none, some w7010, some w50, none, none, none, none,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w397, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, some w906, some w7493, some w32943,
  none, none, none, none, none, none, none, some w39, none, some w11780, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w245, some w2750, none,
  some w28772, some w141, none, none, some w1477, some w273, some w15, some w258, some w3158, none, some w28774, some w142,
  none, none, none, none, none, none, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w684, some w8642, none, none, none, none,
  none, some w239, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w232, some w90, some w28702, some w13249, none, none, none, none, none, none, none, some w1552,
  some w11474, some w29963, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w14552,
  none, none, some w1615, some w6879, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w24664, some w14840, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6074
]
private def group10_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 443799937825, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 443799937810, 508224447250, 0,
  662320940050, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265169750, 728065258870, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728065258855, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27188110113, 31483077409, 0,
  41395058753, 45507564321, 0, 0, 15729120274, 18648507154, 23211909906, 27188110098, 31483077394,
  0, 41395127314, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 40926261780, 45507490324, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390737238, 45504078678, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 40870491495, 45504078679, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1736725266,
  0, 0, 2557891346, 2844021522, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554405718, 2844005206, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019337
]⟩

private def group10_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901576274703, group10_pathWords7, 3, [1, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group10_pathWords7.checked 17901576274703 = true from checked_of_cells (cells := group10_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w132, none, some w13428, none, none, none,
  some w26, some w2, none, some w600, some w131, none, some w354, some w50, none, none, none, some w476,
  none, none, some w11685, none, none, some w56, none, none, none, none, some w27, some w109,
  some w3186, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w3198, none,
  none, none, none, none, none, none, none, some w39, some w32186, some w15772, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w51, none, none, some w708, none, some w124, some w771,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w352, none, some w1116, some w3294, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18856, some w1184, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  some w6396, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, none, some w3132, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w7832, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group10_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 508224447265, 0, 662269491265,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508224447250, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508183218595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508183161220, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662368757095, 728065320295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18630613554, 0, 0, 31764027954,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373936724, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40870552935, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  1985250066, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 0, 2557891092, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843944295,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group10_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584138895, group10_pathWords8, 2, [1, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords8.checked 17901584138895 = true from checked_of_cells (cells := group10_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w2306, none, some w132, some w107, some w38, some w1516, none, none,
  some w26, some w2, some w6190, none, some w131, some w473, some w354, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w374, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w4150, some w188,
  some w2023, some w1750, none, none, some w17, some w51, some w15, some w258, some w7337, some w607, some w2298, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, none, some w564, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1796, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, some w12605, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group10_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371307676705, 0, 508224447265, 591152960545, 662372242465,
  728069731105, 0, 0, 251665994770, 298089816850, 371307676690, 0, 508224447250, 591152960530,
  662372242450, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31736824865, 36946990113,
  40874963745, 45504357153, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31736824850,
  36946990098, 40874963730, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926126405, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 2554684178, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group10_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584273951, group10_pathWords9, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group10_pathWords9.checked 17901584273951 = true from checked_of_cells (cells := group10_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w1189, some w38, some w13491, none, none,
  none, some w2, some w1300, some w83, some w131, none, none, some w13490, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, some w127,
  some w196, some w568, none, none, none, none, none, none, some w5, none, none, some w700,
  none, none, none, none, none, none, none, some w6, none, some w1833, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w202, some w245, some w281, none,
  some w13095, some w1335, none, none, some w17, some w51, some w203, some w258, some w708, some w2340, some w13094, some w1348,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w1675, none, none, none, none, none, none,
  some w96, some w23, some w1708, some w3297, none, none, none, none, none, none, none, some w115,
  some w2984, some w4626, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w8385, none, none, none, some w4754, some w3053, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12617, some w7299, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17801
]
private def group10_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591150871585, 662372242465,
  728071820065, 0, 0, 0, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  0, 728071820050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 662249441125, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118727510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728066241895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 22675039009, 27188110113, 32373953569, 0,
  40877052705, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36946929474, 40877052690, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45507420469, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40923960150, 45504140118, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40871474535, 45504148839, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450476321, 0, 0,
  0, 2557760289, 2844021537, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557747509, 2844008757, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740352137
]⟩

private def group10_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584401175, group10_pathWords10, 3, [0, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group10_pathWords10.checked 17901584401175 = true from checked_of_cells (cells := group10_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, none, some w38, some w208, none, none,
  some w26, some w2, some w1300, some w83, some w131, none, some w354, some w207, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w374, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w245, some w4150, some w188,
  some w1646, some w1750, none, none, some w17, some w51, some w203, some w258, some w7337, some w607, some w1621, some w1749,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, some w546, none, none, none, none,
  none, some w239, some w86, some w2601, some w564, some w1274, none, none, none, none, none, none,
  some w232, some w90, some w1873, some w1923, none, none, none, none, none, none, none, some w268,
  some w657, some w1796, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6045, none,
  none, none, some w12605, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5498, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w3517
]
private def group10_pathWords11 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 0, 662372242465,
  728118944545, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 0,
  662372242450, 728118944530, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 728120893765, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27188110113, 31736824865, 36946990113,
  40924177185, 45504357153, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31736824850,
  36946990098, 40924177170, 45504357138, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 45507555860, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40926126405, 45507555653, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 45507420470, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45504140135, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1418158866, 0,
  0, 0, 2554684178, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557882693, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867209
]⟩

private def group10_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584405023, group10_pathWords11, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords11.checked 17901584405023 = true from checked_of_cells (cells := group10_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1301, some w84, some w132, some w107, some w38, some w1516, none, none,
  some w26, some w2, some w1300, some w83, some w131, some w473, some w354, some w1515, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  none, none, none, none, none, none, none, none, none, some w31, none, some w694,
  some w650, some w1937, none, none, none, none, none, none, some w34, none, none, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w245, some w1344, some w1902,
  some w2023, some w283, none, none, some w17, some w51, some w203, some w258, some w708, some w246, some w2298, some w771,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, none, none, none, none, none, none, none, none,
  none, some w239, some w86, some w2601, some w3408, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w11073, none,
  none, none, some w398, some w8459, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w5780, some w2069, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4128
]
private def group10_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371322364705, 434991899425, 508224447265, 591152960545, 662372242465,
  728069731105, 0, 0, 251665994770, 298089816850, 371322364690, 434991899410, 508224447250, 591152960530,
  662372242450, 728069731090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 662265169765, 728066242405, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27188110113, 31764027953, 36947060033,
  40874963745, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27188110098, 31764027954,
  36947060034, 40874963730, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946659173, 40871475045, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450476306, 0,
  0, 0, 2557891602, 2844029714, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557681989, 2843943237, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2742441097
]⟩

private def group10_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584531999, group10_pathWords12, 3, [1, 4, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group10_pathWords12.checked 17901584531999 = true from checked_of_cells (cells := group10_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w132, none, some w38, some w11, none, none,
  none, some w2, none, none, some w131, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w3186, none, some w62, none, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w3198, none,
  none, none, none, none, none, none, none, some w6, some w1163, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w2598, none,
  some w1727, some w283, none, none, some w17, some w51, some w15, some w258, some w708, none, some w267, none,
  none, none, none, some w522, none, none, some w248, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, none, some w1555, some w326, none, none, none, none,
  none, some w146, some w21, none, some w282, some w734, none, none, none, none, none, none,
  some w159, some w23, some w1623, some w192, none, none, none, none, none, none, none, some w200,
  some w18981, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2737, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w7832, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w7813
]
private def group10_pathWords13 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508224447250, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  508183161220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249686375, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31761930801, 0,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 41398265154, 0, 0, 0, 0, 17807411619, 0, 0,
  31763630499, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 41398265124, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 43774150501, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390605398, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41398052199, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985250081,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843944295,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735887497
]⟩

private def group10_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901588333207, group10_pathWords13, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 40
  validPaths := (show group10_pathWords13.checked 17901588333207 = true from checked_of_cells (cells := group10_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, some w132, none, some w38, some w11, none, none,
  none, some w2, none, some w661, some w131, none, some w15685, none, none, none, none, some w1026,
  none, none, some w15573, none, none, some w0, none, none, none, none, some w7, some w344,
  some w10408, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  some w196, none, none, none, none, none, none, none, some w5, none, some w8728, none,
  none, none, none, none, none, none, none, some w6, some w32188, some w19964, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, none, none, some w1344, none,
  some w79, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w895, none, some w1225, some w4178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w18857, some w3175, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w2737, none, some w193, some w10093, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w2431, some w7831,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w9148, some w14838, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12656
]
private def group10_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 508224447265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 508224447250, 0,
  662252714050, 0, 0, 0, 0, 283826948515, 0, 0, 508167489955,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  508167432580, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662265219190, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662368818535, 728066364775, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 0, 0, 31764027953, 0,
  40926265905, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 32373940564, 0, 40926253860, 43896951076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40871597415, 45503092071, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1985250081,
  0, 2557891617, 2843944017, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557890852, 2843943252, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553419111, 2843940199,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736870537
]⟩

private def group10_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901584138839, group10_pathWords14, 2, [0, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords14.checked 17901584138839 = true from checked_of_cells (cells := group10_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w19484,
  some w699, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w213, some w2533, some w14, some w18315, some w275, none,
  some w1299, some w1037, none, none, none, some w51, some w15, none, some w289, none, some w124, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w176, none, none,
  none, none, some w5802, some w986, some w18405, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9113, some w1685, some w3379, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, some w2143, none, none, none, none, none, none,
  none, none, none, some w7271
]
private def group10_pathWords15 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 443011408660,
  508292641300, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15729124641, 18563504689, 23211909921, 27688213041, 31768290081, 0,
  41391973697, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27256304148, 30694548244, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736778516, 2023371284, 2271552276, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 2309165654, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170535
]⟩

private def group10_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592593039, group10_pathWords15, 3, [3, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group10_pathWords15.checked 17901592593039 = true from checked_of_cells (cells := group10_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w1823, some w740, some w383, some w8012, some w387, some w431, some w9464, some w6216, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w19440, none,
  some w72, none, some w757, some w4041, none, none, none, none, none, some w3705, none, some w252,
  none, some w154, none, none, none, none, none, none, some w1004, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w1013, none, none,
  none, none, none, none, none, none, some w722, none, none, none, none, none,
  none, none, none, none, none, some w1545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11265, some w202, some w7326, some w2254, some w1286,
  some w80, some w1335, none, none, some w3142, some w3969, some w203, some w4996, some w2253, some w10242, some w85, some w1348,
  none, none, none, none, none, none, none, none, some w2895, some w5300, none, none,
  none, none, some w26550, some w14990, some w582, some w266, some w5566, some w10363, none, none, none, none,
  none, some w6105, some w3984, some w4358, some w1182, some w919, none, none, none, none, none, none,
  some w15069, none, some w5843, some w8635, none, none, none, none, none, none, none, some w2502,
  some w28514, some w29993, none, none, none, none, none, none, none, none, some w28739, some w15379,
  none, none, none, none, none, none, none, none, none, some w19096, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, none, none, some w4754, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w12608, some w12731,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17765
]
private def group10_pathWords16 : PathTable 10 := ⟨#[
  0, 165160720945, 251665864225, 306646197025, 380544251425, 443548279585, 517983196705, 591150741025, 662305265185,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 380544034420, 0,
  517982987860, 0, 662249568340, 728120824660, 0, 0, 0, 0, 0,
  421236672325, 0, 591146411845, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 499702706470, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728087270215, 0, 0,
  0, 0, 0, 0, 0, 0, 662249567320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388427145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18162931233, 22675039009, 27721767473, 31231419169, 36946859553,
  40926266145, 45507433249, 0, 0, 15729116514, 19165387314, 22675038994, 27721767474, 31231419154,
  36946921314, 40926266130, 45507433234, 0, 0, 0, 0, 0, 0,
  0, 0, 40924176915, 45507434019, 0, 0, 0, 0, 23784007284,
  26327291988, 32373941844, 36946650708, 40926057300, 45505454388, 0, 0, 0, 0,
  0, 26368116549, 32373936741, 36946732869, 40926057285, 45507551541, 0, 0, 0,
  0, 0, 0, 31231419174, 0, 40924164390, 45505327398, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40892502855, 45505454919, 0,
  0, 0, 0, 0, 0, 0, 0, 41391912024, 43774276696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795301769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 0,
  0, 2557760289, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2555781428, 2844090932, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735891849
]⟩

private def group10_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592791847, group10_pathWords16, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group10_pathWords16.checked 17901592791847 = true from checked_of_cells (cells := group10_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2002, some w2907, some w107, none, some w11, none, none,
  some w26, some w2, some w285, some w6982, some w2834, some w473, none, some w50, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, some w7448,
  some w699, none, none, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w813, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w482, none, some w274, none, some w1971, none, none,
  none, some w2153, none, none, none, some w273, none, some w2168, none, none, none, some w2173,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w986, none, none, none, some w30000, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1434, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  none, some w1411, none, none, none, some w11232, none, none, none, some w2064, none, some w3052,
  none, none, none, some w25721, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11085, none, none, none, some w3138,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6867
]
private def group10_pathWords17 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 443364693025, 508292641345, 591152960545, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 443364693010, 508292641090, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 443868131860,
  508292641300, 0, 0, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 0, 18648507169, 0, 27741758241, 0, 0,
  0, 45505475361, 0, 0, 0, 18648507154, 0, 27741758226, 0,
  0, 0, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256304148, 0, 0, 0, 45505524244, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 0, 1703519009, 0,
  0, 0, 2844095265, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 2844095250, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703358996, 0, 0, 0, 2844209684, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736866678
]⟩

private def group10_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593182751, group10_pathWords17, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords17.checked 17901593182751 = true from checked_of_cells (cells := group10_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w7448,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w274, some w14, some w1971, some w275, some w6932,
  some w1299, some w7994, none, none, some w1477, some w273, some w15, some w2168, some w289, some w5558, some w124, some w88,
  none, none, none, some w18073, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w1582, some w986, some w12898, some w407, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, some w3052,
  none, none, none, some w2488, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6392, none, none, none, some w17947,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w8441
]
private def group10_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 443868131860,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18648507169, 23211909921, 27741758241, 31768290081, 36946736449,
  41391973697, 45505475121, 0, 0, 15729120274, 18648507154, 23211909906, 27741758226, 31768290066,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 17489562019, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23498207764,
  27256304148, 31551271444, 36946736724, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 1703518994,
  0, 0, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1703355156, 0, 0, 0, 2844094996, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735896662
]⟩

private def group10_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901593117199, group10_pathWords18, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 51
  validPaths := (show group10_pathWords18.checked 17901593117199 = true from checked_of_cells (cells := group10_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w2002, some w2907, some w107, some w38, some w750, none, none,
  some w26, some w2, some w285, some w6982, some w2834, some w473, some w354, some w3451, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w699, none, none, some w7023, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w457,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w10144, some w275, some w1902,
  some w1482, some w2153, none, none, some w17, some w51, some w15, some w9229, some w289, some w246, some w4601, some w2173,
  none, none, none, none, none, none, none, none, some w16, some w93, none, none,
  none, none, some w201, some w986, some w2148, none, some w8572, some w13256, none, none, none, none,
  none, some w239, some w86, none, none, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w679, none, none, none, none, none, none, none, some w268,
  some w657, some w2606, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w24691, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1992
]
private def group10_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 443364693025, 508292641345, 591152960545, 662372242465,
  728055043105, 0, 0, 251665994770, 298089816850, 371390558530, 443364693010, 508292641090, 591152960530,
  662372242450, 728055043090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 0, 728087605780, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27256304193, 31768290081, 36947060033,
  40860275745, 45505475361, 0, 0, 15729124674, 18630613554, 23211909906, 27256303938, 31768290066,
  36947060034, 40860275730, 45505475346, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 0, 40892838420, 45505475348, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40854701415, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2555802386, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736866697
]⟩

private def group10_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901601047071, group10_pathWords19, 3, [1, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords19.checked 17901601047071 = true from checked_of_cells (cells := group10_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w960, some w1, some w383, some w78, some w387, some w440, some w107, some w38, some w13, none, none,
  none, some w382, none, some w386, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, some w1220, none, none, none, none, none, some w4, none, some w127,
  none, some w568, none, none, none, none, none, none, some w5, none, some w559, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w495, none, none, none, none, none,
  none, none, none, none, none, some w887, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6097, some w202, some w3270, some w2254, none,
  some w80, some w11622, none, none, some w17, some w3969, some w203, some w4996, some w2253, some w246, some w85, some w11621,
  none, none, none, none, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w406, some w956, none, some w2679, some w3690, none, none, none, none,
  none, some w87, some w21, some w1066, some w2392, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w2606, none, none, none, none, none, none, none, none, some w5034, some w3854,
  none, none, none, none, none, none, none, none, none, some w4381, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1895, none, none, some w14688, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w1308, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group10_pathWords20 : PathTable 10 := ⟨#[
  0, 156604340785, 251665994785, 306646197025, 371390559265, 443548279585, 508292641825, 591152960545, 662372242465,
  728121033505, 0, 0, 0, 306646197010, 0, 443548279570, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 728087605540, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 728048486245, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249437270, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249436760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386338185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165387313, 22675039009, 27256304673, 31231419169, 0,
  40926266145, 45505344289, 0, 0, 15729124674, 19165387314, 22675038994, 27721767474, 31231419154,
  36947060034, 40926266130, 45505344274, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27256303908, 31768290084, 0, 40892838180, 45505475364, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946724709, 40853718885, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45505323319, 0,
  0, 0, 0, 0, 0, 0, 0, 41391781464, 43774146136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793212809, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1736786721, 0,
  0, 2555671329, 2844082977, 0, 0, 0, 0, 0, 0,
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

private def group10_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901601309239, group10_pathWords20, 3, [0, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group10_pathWords20.checked 17901601309239 = true from checked_of_cells (cells := group10_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w6983, some w440, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w1113, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1971, some w275, none,
  none, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w2538, none, none, some w6970, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, some w192, none, none, none, none, none, none, none, none,
  none, some w1486, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, some w9116, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17370, some w9119, none, none, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865, none, none, some w3136, none, none, none, none,
  none, none, none, none, none, some w25685
]
private def group10_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443868132385, 508292641825, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27741758241, 31768290081, 0,
  0, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31551271204, 0, 0, 45507486004, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 1971954465,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733832996, 1985491236, 0, 0, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350, 0, 0, 2843939414, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843939415
]⟩

private def group10_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901601440439, group10_pathWords21, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords21.checked 17901601440439 = true from checked_of_cells (cells := group10_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w884, none, none, some w38, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w3884, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1971, none, none,
  some w2343, some w283, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, none, none, some w18982, some w4178, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5839, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1411, none, none, some w193, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17370, none, none, some w2431, some w14777,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w6878, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group10_pathWords22 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690801745, 0, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662372241700, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27741758241, 0, 0,
  41398260769, 43896951841, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 41398260004, 43896951076, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40853718390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1703519009, 0,
  0, 2557891617, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1733832996, 0, 0, 2557890852, 2743554340, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843943254, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group10_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901601440343, group10_pathWords22, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords22.checked 17901601440343 = true from checked_of_cells (cells := group10_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w6983, some w440, none, some w38, some w13, none, none,
  none, some w2, none, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1971, some w275, none,
  none, some w973, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, some w2538, none, none, some w1626, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w96, none, none, some w192, none, none, none, none, none, none, none, none,
  none, some w1486, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1895, some w9116, none, none, some w1538, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, some w9119, none, none, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w5510
]
private def group10_pathWords23 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 443868132385, 508292641825, 0, 662372242465,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27741758241, 31768290081, 0,
  0, 45507494689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 31551271204, 0, 0, 45507490084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45503030359, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1736786721, 1971954465,
  0, 0, 2844082977, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 1985491236, 0, 0, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843944023
]⟩

private def group10_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901601440567, group10_pathWords23, 2, [0, 3, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords23.checked 17901601440567 = true from checked_of_cells (cells := group10_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w1378,
  some w112, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, some w129, some w1474,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w274, none, some w1971, none, none,
  some w2343, some w141, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w406, none, none, some w162, some w1626, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w2025, some w192, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1411, none, none, some w772, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w4538, none, none, some w9150, some w3382,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1386, some w3815, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1107
]
private def group10_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 443868131620,
  508292641060, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 662249429110, 728048485750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18648507169, 0, 27741758241, 0, 0,
  41398260769, 45507564321, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27256303908, 0, 0, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606166, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1703519009, 0,
  0, 2557891361, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1736782116, 0, 0, 2557817124, 2844078372, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2553357398, 2843874134, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883657
]⟩

private def group10_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901605634839, group10_pathWords24, 2, [0, 3, 5, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group10_pathWords24.checked 17901605634839 = true from checked_of_cells (cells := group10_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, none, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1698, none, some w62, some w801, none, none, none, none, none, some w4, some w198, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w342, none, none, some w1673, none,
  some w2604, some w1404, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w484, none, some w1555, some w165, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w170, some w1184, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, some w850, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, none, some w1442, some w9188,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w7801, some w2873, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2328
]
private def group10_pathWords25 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 0, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  509115306580, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18631729953, 0, 0, 32373957921, 0,
  41398195233, 45503370273, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 31819706660, 0, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137993, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 1988731681,
  0, 2553697313, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 0, 2557882660, 2844143908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2553357671, 2843874151,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2741322377
]⟩

private def group10_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901638668951, group10_pathWords25, 2, [0, 3, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group10_pathWords25.checked 17901638668951 = true from checked_of_cells (cells := group10_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w2493, some w1673, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w319, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w9324, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1553, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6400, some w11137, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w24459, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17575
]
private def group10_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27153439281, 32373957921, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36946997844, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946997829, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2023372321,
  2309186849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309186852, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309186855
]⟩

private def group10_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095915671, group10_pathWords26, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords26.checked 17902095915671 = true from checked_of_cells (cells := group10_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w1972, some w281, some w1586,
  some w418, some w141, none, none, some w17, some w51, some w15, some w373, none, some w246, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w1388, some w162, some w365, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9967,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group10_pathWords27 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27793175841, 32373953569, 36947060001,
  41397146657, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36947060004, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161267489, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group10_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095977367, group10_pathWords27, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group10_pathWords27.checked 17902095977367 = true from checked_of_cells (cells := group10_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7847, some w14, some w1972, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w162, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w234, some w5868,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9967,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group10_pathWords28 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626349345, 23211909921, 27793175841, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161267489, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group10_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095979415, group10_pathWords28, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords28.checked 17902095979415 = true from checked_of_cells (cells := group10_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w7847, some w14, some w2145, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1447, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w234, some w5868,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w12489, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11070, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w3137
]
private def group10_pathWords29 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626349345, 23211909921, 27181811505, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1446480161, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446480164, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844209445
]⟩

private def group10_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095981207, group10_pathWords29, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group10_pathWords29.checked 17902095981207 = true from checked_of_cells (cells := group10_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w59, some w107, none, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7847, some w14, some w4777, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, none, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1447, some w160, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w181, some w5598, none, none, none, none, none, none, none, some w1468,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1711, some w5868,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9967,
  some w12489, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w11070, none, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group10_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983327265, 591152960545, 0,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626349345, 23211909921, 27792655665, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 40926122565, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 40922850390, 45507367974, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161267489, 1446480161, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446480164, 0, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group10_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095981335, group10_pathWords30, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords30.checked 17902095981335 = true from checked_of_cells (cells := group10_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2117, some w14, some w2145, some w820, some w1586,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w319, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1239, some w2993, none, none, none, none,
  none, some w146, some w21, some w1447, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w23722, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9980, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group10_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630289697, 23211909921, 27181811505, 31763634737, 36947060001,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 40922850900, 45507351124, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36947059269, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450420513, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450420516, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group10_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096042647, group10_pathWords31, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords31.checked 17902096042647 = true from checked_of_cells (cells := group10_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1189, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w67, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w202, some w1688, some w281, some w8555,
  some w4372, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, none, some w1348,
  none, none, none, some w134, some w3056, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w9226, some w21, some w1692, some w3679, some w1675, none, none, none, none, none, none,
  some w1283, some w13040, some w5843, some w6969, none, none, none, none, none, none, none, some w10243,
  some w2024, none, none, none, none, none, none, none, none, none, some w10298, some w11596,
  none, none, none, none, none, none, none, none, none, some w10334, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w5765, some w149, none, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11092, none, some w24266, none, none, none, none,
  none, none, none, none, none, some w14628
]
private def group10_pathWords32 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591150871585, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 22675039009, 27173422881, 32373953569, 36946921249,
  41395057697, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 0, 45507433234, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36946650949, 41390597957, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36946921254, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946928199, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41395037304, 45400413304,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43845306249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1403619105, 1737073441, 0,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040181, 0, 2269289013, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269458726
]⟩

private def group10_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096173847, group10_pathWords32, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords32.checked 17902096173847 = true from checked_of_cells (cells := group10_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, none, none, none, none, none, none, none, some w5, some w905, none, some w91,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w202, some w10140, some w820, some w18668,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w134, some w3056, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w3679, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23675, some w149, none, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w12520, none, some w631, none, none, none, none,
  none, none, none, none, none, some w17577
]
private def group10_pathWords33 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 22675039009, 27186669857, 31763634737, 36815849265,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41390597957, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416866081, 1737073441, 0,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731891781, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309190694
]⟩

private def group10_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096304663, group10_pathWords33, 3, [0, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords33.checked 17902096304663 = true from checked_of_cells (cells := group10_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w352, some w407, some w343, some w474, none, none, none, none,
  none, some w146, some w21, some w284, none, some w588, none, none, none, none, none, none,
  some w159, some w23, some w1250, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group10_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36327037489,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373936724, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390589302, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group10_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096433815, group10_pathWords34, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords34.checked 17902096433815 = true from checked_of_cells (cells := group10_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, none, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w2212,
  some w418, some w41, none, none, some w17, some w273, some w15, some w303, none, some w246, none, none,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w2083, none, none, none, none,
  none, some w87, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w17545, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group10_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 31763634737, 36947055649,
  41397146657, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2300802644, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group10_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096564759, group10_pathWords35, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords35.checked 17902096564759 = true from checked_of_cells (cells := group10_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w1421,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w3414, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, some w7788, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, some w515, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group10_pathWords36 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36344932641,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 43843229814, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 2023372065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group10_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100040599, group10_pathWords36, 3, [0, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group10_pathWords36.checked 17902100040599 = true from checked_of_cells (cells := group10_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w483, some w820, some w2754,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, none,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w343, some w326, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w588, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w24013, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w2661, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group10_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181750833, 31763634737, 36344863281,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1985124913,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group10_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100105879, group10_pathWords37, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 34
  validPaths := (show group10_pathWords37.checked 17902100105879 = true from checked_of_cells (cells := group10_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, none, some w142,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w919, none, none, none, none, none, none,
  some w1283, some w23, some w2216, some w1195, none, none, none, none, none, none, none, some w1468,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, none, some w14576, some w2067, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w1476, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w11135
]
private def group10_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 0, 45507564306, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 41394907254, 45507285846, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 0, 1985194273,
  2309182497, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2271555876, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309182503
]⟩

private def group10_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100106007, group10_pathWords38, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords38.checked 17902100106007 = true from checked_of_cells (cells := group10_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w59, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w4345, some w188,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w254, none, none, none,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w1355,
  some w35, some w3293, none, none, none, none, none, none, none, none, some w1449, some w37,
  none, none, none, none, none, none, none, none, none, some w1625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6400, some w9137, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w9138, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group10_pathWords39 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 517983327265, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32365631025, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 43861158279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43861157769, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 2023372321,
  2309187361, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309187364, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group10_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100109847, group10_pathWords39, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords39.checked 17902100109847 = true from checked_of_cells (cells := group10_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w2145, some w1673, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w1388, some w2214, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w5868,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w5483, some w472, none, none, none, some w642,
  none, none, none, none, none, some w1787, none, none, none, some w3137, none, none,
  none, none, none, none, none, none, none, some w2144
]
private def group10_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181811505, 32373957921, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36947060004, 40926122580, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1446680612, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 1737073445, 0, 0, 0, 2844209445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209750
]⟩

private def group10_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100173463, group10_pathWords40, 3, [3, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords40.checked 17902100173463 = true from checked_of_cells (cells := group10_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w705, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w14, some w2145, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w15, none, none, some w246, none, none,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w4184, none, none, none, none,
  none, some w87, some w21, some w1447, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, none, some w6846, some w7272, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w12589, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group10_pathWords41 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 23211909921, 27181811505, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45507356244, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 0, 1982372401,
  2309191201, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2309191204, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group10_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100236823, group10_pathWords41, 3, [0, 3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group10_pathWords41.checked 17902100236823 = true from checked_of_cells (cells := group10_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, none, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w2145, some w4345, some w188,
  some w1483, some w41, none, none, some w17, some w51, some w15, none, some w254, some w246, none, some w1695,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w1355,
  some w35, some w4625, none, none, none, none, none, none, none, none, some w1376, some w5868,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6383,
  none, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w642
]
private def group10_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 0,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181811505, 32365631025, 36946990113,
  40923190305, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 0, 45507372354, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 41390589287, 45502191159, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45403693944,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164146721, 0, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209444
]⟩

private def group10_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100238871, group10_pathWords42, 3, [0, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group10_pathWords42.checked 17902100238871 = true from checked_of_cells (cells := group10_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w1362, some w84, some w11684, some w15628, none, some w4867, none, none,
  none, some w2, some w1361, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w741, none, none, none, none, some w4189, none,
  some w72, none, some w62, some w135, none, none, none, none, none, some w3705, some w1244, some w252,
  some w1101, some w1680, none, none, none, none, none, none, none, none, some w260, some w1254,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, some w11244, some w14892, some w340, some w202, some w2387, some w18409, some w27686,
  some w6147, some w4831, none, none, some w3142, some w359, some w203, some w2386, none, none, none, none,
  none, none, none, some w134, some w11296, some w1311, some w11344, some w15162, some w2895, some w15502, none, none,
  none, none, some w7313, some w5247, some w582, some w266, some w584, some w326, none, none, none, none,
  none, some w6105, some w15120, some w2813, some w2547, some w2126, none, none, none, none, none, none,
  none, none, some w7404, some w13169, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12491, none, some w23972, some w14629, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17472, some w24450, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24451
]
private def group10_pathWords43 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 370567389985, 434991899425, 499661707825, 580984674865, 0,
  728118944305, 0, 0, 0, 298089816850, 370567389970, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 369924675700, 0,
  517982987860, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  421236672325, 517982987845, 591146411845, 662249698885, 700391650885, 0, 0, 0, 0,
  0, 0, 0, 0, 662249698390, 700391650390, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10275559985, 15729116705, 18916942625, 22675039009, 26970006305, 31228860977, 36312357425,
  40924176945, 45507434017, 0, 0, 15729116514, 18916942610, 22675038994, 26970006290, 0,
  0, 0, 0, 0, 0, 0, 18630611475, 23160459795, 27186991635,
  31228856739, 36311542179, 40924176915, 45507437075, 0, 0, 0, 0, 23122843764,
  26327292020, 32373941844, 36946650708, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 26368116549, 32373941829, 36946650693, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 0, 0, 41390606150, 43774478150, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1447528737, 0, 1952619057,
  2269471281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371365, 2309170757, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309170759
]⟩

private def group10_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100310535, group10_pathWords43, 3, [0, 4, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords43.checked 17902100310535 = true from checked_of_cells (cells := group10_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w930, some w84, some w143, some w107, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w1191, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w905, some w260, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2117, some w202, some w10140, some w820, some w4357,
  some w418, some w41, none, none, some w17, some w51, some w203, some w692, none, some w246, none, none,
  none, none, none, some w134, some w2074, some w1311, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, none, some w407, some w343, some w2083, none, none, none, none,
  none, some w87, some w21, some w1692, some w1922, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w1376, some w37,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w9992, some w5778, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23960, some w1372, none, none, none, none, none, none,
  none, none, none, some w4753
]
private def group10_pathWords44 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371316005425, 434991899425, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146415190, 662249698390, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630289697, 22675039009, 27186669857, 31763634737, 36813760305,
  41397146657, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 0, 0, 0, 0, 0, 18630611475, 23207250339, 27186991635,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 45400421972, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650949, 41390606149, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 1948817969,
  2309190689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1940464726, 2268144726, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165639
]⟩

private def group10_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100496919, group10_pathWords44, 3, [0, 5, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords44.checked 17902100496919 = true from checked_of_cells (cells := group10_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w2156, some w143, some w148, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w97, some w62, some w135, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w820, some w4590,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w407, some w343, some w326, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w588, none, none, none, none, none, none,
  some w96, some w23, some w2025, some w2899, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  none, some w149, none, some w751, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group10_pathWords45 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 443793578545, 508218087985, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 591146415700, 662249698900, 700391650900, 0, 0, 0, 0, 0,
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
  27793174820, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390606166, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 0, 1737073441, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group10_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100627991, group10_pathWords45, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords45.checked 17902100627991 = true from checked_of_cells (cells := group10_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w281, some w2212,
  some w418, some w141, none, none, some w17, some w273, some w15, some w303, none, some w246, none, some w142,
  none, none, none, some w134, none, some w1869, some w248, some w324, some w16, some w333, none, none,
  none, none, some w432, some w22, some w2077, some w1996, some w162, some w1626, none, none, none, none,
  none, some w87, some w21, none, some w282, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w286,
  some w35, some w1389, none, none, none, none, none, none, none, none, some w1376, some w1485,
  none, none, none, none, none, none, none, none, none, some w1450, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w4115,
  none, some w149, none, none, none, some w2114, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3815
]
private def group10_pathWords46 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32373953569, 36947055649,
  41397146657, 45507564321, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  36947060034, 0, 45507564306, 0, 0, 0, 18630611475, 0, 27737098659,
  31763630499, 36344965539, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 31763109924, 36344932644, 40926261540, 45507490084, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41397146664, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879056009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1161467937, 0, 1737073441, 0,
  0, 0, 2844218145, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874134
]⟩

private def group10_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100693783, group10_pathWords46, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 43
  validPaths := (show group10_pathWords46.checked 17902100693783 = true from checked_of_cells (cells := group10_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w1421,
  some w1727, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, some w319, none, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w1577, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, some w192, none, none, none, none, none, none, none, some w1468,
  some w170, some w5298, none, none, none, none, none, none, none, none, some w1711, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w4117, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group10_pathWords47 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36344932641,
  41398265121, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 22588918179, 0,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 40853718375, 45503300199, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450742321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group10_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104234903, group10_pathWords47, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords47.checked 17902104234903 = true from checked_of_cells (cells := group10_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, none, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w2493, some w2334, some w2754,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w319, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w1555, some w2220, none, none, none, none,
  none, some w146, some w21, some w284, some w1577, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  some w4117, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1990, some w472, none, none, none, none,
  none, none, none, none, none, some w1787
]
private def group10_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 0, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27153439281, 31763634225, 36344863281,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41398265124, 45503030868, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41398264389, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 1450742321, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717476, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445
]⟩

private def group10_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104300183, group10_pathWords48, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords48.checked 17902104300183 = true from checked_of_cells (cells := group10_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w59, some w107, some w38, some w542, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w4777, some w281, some w188,
  some w1448, some w141, none, none, some w17, some w51, some w15, some w373, some w254, some w246, some w267, some w142,
  none, none, none, some w134, none, none, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w1996, some w162, some w165, none, none, none, none,
  none, some w87, some w21, some w1872, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w14597, none, none, some w1308, none, none, none, none,
  none, none, none, none, none, some w17881
]
private def group10_pathWords49 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 517983327265, 591152960545, 662372242465,
  728120906785, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27792655665, 32373953569, 36946990113,
  40926139425, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 32373957954,
  36947060034, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36344932644, 40926261540, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36343288389, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2022851894, 0, 0, 2843944022, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837730871
]⟩

private def group10_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104367895, group10_pathWords49, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords49.checked 17902104367895 = true from checked_of_cells (cells := group10_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w107, some w38, some w750, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, none, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5519, some w14, some w2145, some w2334, some w1586,
  some w1482, some w283, none, none, some w17, some w51, some w15, none, none, some w246, some w267, some w2221,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w1388, some w1555, some w6186, none, none, none, none,
  none, some w146, some w21, some w284, none, some w189, none, none, none, none, none, none,
  some w159, some w23, some w181, some w1003, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w149, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w642,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3136
]
private def group10_pathWords50 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 0, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630281505, 23211909921, 27181811505, 31763634225, 36947060001,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36947060004, 41398265124, 45503440164, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 40922850390, 45507351126, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 1737073441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844209444, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843939414
]⟩

private def group10_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104429207, group10_pathWords50, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords50.checked 17902104429207 = true from checked_of_cells (cells := group10_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w107, some w38, some w1046, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w14, some w2145, some w4345, some w188,
  some w1483, some w1404, none, none, some w17, some w51, some w15, none, some w254, some w246, some w267, some w1695,
  none, none, none, some w134, none, some w277, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w5297,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, some w3131, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2657, none, none, some w2329, none, none, none, none,
  none, none, none, none, none, some w17881
]
private def group10_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 591152960545, 662372242465,
  728117957665, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 23211909921, 27181811505, 32365631025, 36946990113,
  40923190305, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  36947060034, 41398265154, 45507372354, 0, 0, 0, 18630611475, 0, 27181681059,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 45403694904,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 2016826401,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016486486, 0, 0, 2844205366, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2837730871
]⟩

private def group10_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104433175, group10_pathWords51, 3, [0, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 31
  validPaths := (show group10_pathWords51.checked 17902104433175 = true from checked_of_cells (cells := group10_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w1189, some w38, some w5920, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, none, none, some w2099,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w14940, some w202, some w15023, some w281, some w12979,
  some w8570, some w1335, none, none, some w17, some w51, some w203, some w692, none, some w2340, some w267, some w1348,
  none, none, none, some w134, some w3056, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1620, some w1996, some w162, some w365, none, none, none, none,
  none, some w9226, some w21, some w4358, some w1577, some w1675, none, none, none, none, none, none,
  some w1283, some w27678, some w5843, some w6969, none, none, none, none, none, none, none, some w10243,
  some w4600, some w15484, none, none, none, none, none, none, none, none, some w10298, some w29747,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w12486, some w1703, none, none, none, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w11092, none, none, none, some w8464, none, none,
  none, none, none, none, none, none, none, some w12724
]
private def group10_pathWords52 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591150871585, 662372242465,
  728052954145, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728118931750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 19165055265, 22675039009, 27721435425, 32373953569, 36311378209,
  40858186785, 45507433249, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36946929474, 41398265154, 45507433234, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 26381687349, 32373936709, 36946732869, 41398264389, 45507420469, 0, 0, 0,
  0, 0, 0, 32373953574, 36311378214, 40924164390, 45507433254, 0, 0,
  0, 0, 0, 0, 0, 36946928199, 40853726535, 45503308359, 0,
  0, 0, 0, 0, 0, 0, 0, 41395037304, 45405914424,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1417187889, 1699185441, 0,
  0, 0, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737040181, 0, 0, 0, 2844213813, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843956262
]⟩

private def group10_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104496919, group10_pathWords52, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords52.checked 17902104496919 = true from checked_of_cells (cells := group10_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w658, some w1, some w3, some w1207, some w84, none, some w107, some w38, some w750, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w705, none, none, none, none, none, some w4, none, some w252,
  none, some w1611, none, none, none, none, none, none, some w5, none, none, some w91,
  none, none, none, none, none, none, none, some w186, none, some w459, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5519, some w202, some w15006, some w2334, some w18668,
  some w1482, some w283, none, none, some w17, some w51, some w203, some w692, none, some w246, some w267, some w2221,
  none, none, none, some w134, some w3056, some w1311, none, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w1239, some w2220, none, none, none, none,
  none, some w87, some w21, some w1447, some w1577, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w192, none, none, none, none, none, none, none, some w2502,
  some w4600, some w8633, none, none, none, none, none, none, none, none, some w2546, some w29746,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w23674, some w1703, none, none, none, some w545, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w2141, none, none, none, some w1194, none, none,
  none, none, none, none, none, none, none, some w2874
]
private def group10_pathWords53 : PathTable 10 := ⟨#[
  0, 164625947185, 251665994785, 298089816865, 369979071025, 434991899425, 0, 591152960545, 662372242465,
  728055043105, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728117618260, 0, 0, 0, 0, 0,
  444690797125, 0, 591146411845, 0, 728048494405, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 728048493895, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630281505, 22675039009, 27186661665, 31763634225, 36815849265,
  40860275745, 43896951841, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  36947060034, 41398265154, 45503440194, 0, 0, 0, 18630611475, 23123691939, 27186991635,
  0, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 40922850900, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947059269, 41398264389, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 40853726535, 45503112519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 45405783864,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1416857889, 1699185441, 0,
  0, 0, 2742440993, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736643141, 0, 0, 0, 2843939397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844209446
]⟩

private def group10_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902104627735, group10_pathWords53, 3, [0, 4, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group10_pathWords53.checked 17902104627735 = true from checked_of_cells (cells := group10_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells54 : List (Option (WordWitness 10)) := [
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
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, some w1703, none, none, none, some w2487, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2801, none, none, none, some w17878,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1308
]
private def group10_pathWords54 : PathTable 10 := ⟨#[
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
  0, 0, 0, 0, 0, 1164411681, 0, 1699185441, 0,
  0, 0, 2743555105, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1702375716, 0, 0, 0, 2837677908, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843944022
]⟩

private def group10_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902105018903, group10_pathWords54, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 39
  validPaths := (show group10_pathWords54.checked 17902105018903 = true from checked_of_cells (cells := group10_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w1678, none, some w3, none, none, none, none, none, some w2098, none, none,
  some w26, some w2, some w730, some w845, some w1111, some w453, some w354, some w50, none, none, none, some w1490,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, some w311, some w598, some w19921, none, none, none, none, none, some w31, none, none,
  none, some w11768, none, none, none, none, none, none, some w34, none, none, some w7020,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w1662, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w2893, none, none, none, some w950, some w7846, some w15, some w1618, some w4581, none, some w124, some w771,
  none, none, none, some w134, some w2666, some w2746, some w4780, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, some w18799, some w13216, none, none, none, none,
  none, some w992, some w86, some w958, some w11464, some w9395, none, none, none, none, none, none,
  some w1022, some w90, some w9335, some w679, none, none, none, none, none, none, none, some w904,
  some w657, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  some w24020, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w11113, none, none, some w25495, none, none, none, none,
  none, none, none, none, none, some w6431
]
private def group10_pathWords55 : PathTable 10 := ⟨#[
  0, 178837218625, 0, 298089816865, 0, 0, 0, 0, 0,
  726445548865, 0, 0, 251665994770, 298089816850, 361154255410, 434890119730, 508217039410, 581519358610,
  662372242450, 728121033010, 0, 0, 0, 298089261475, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 591147398740, 662265427540, 726445528660, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726445547845, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 726445528150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702351229225,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39250781505, 0, 0, 0, 13226113170, 18624322098, 23211909906, 27180702258, 31763544210,
  0, 40926265650, 43896951826, 0, 0, 0, 18630611475, 22572140835, 27180632355,
  31763564835, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 39250761300, 45402846740, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36946712421, 39250780485, 45402845509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 39250760790, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 40854701415, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  1985222706, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371286, 0, 0, 2837677846, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843943271
]⟩

private def group10_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902106363407, group10_pathWords55, 3, [1, 5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group10_pathWords55.checked 17902106363407 = true from checked_of_cells (cells := group10_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w1972, some w281, some w1421,
  some w1727, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w2077, some w1996, some w162, some w365, none, none, none, none,
  none, some w146, some w21, none, some w282, some w1851, none, none, none, none, none, none,
  some w159, some w23, some w2216, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w1485,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w772, some w2070, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2432, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group10_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27793175841, 32373953569, 36344932641,
  41398265121, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36344932644, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41390606181, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41394907254, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45400413816,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891361, 2843956257, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891364, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group10_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108427159, group10_pathWords56, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 41
  validPaths := (show group10_pathWords56.checked 17902108427159 = true from checked_of_cells (cells := group10_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w72, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w483, some w2334, some w2754,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w266, some w1555, some w2220, none, none, none, none,
  none, some w146, some w21, none, some w1577, some w1851, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group10_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987860, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181750833, 31763634225, 36344863281,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946650708, 41398265124, 45503030868, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 41398264389, 45400426341, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group10_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108428951, group10_pathWords57, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords57.checked 17902108428951 = true from checked_of_cells (cells := group10_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, none, some w62, some w801, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1519, some w14, some w483, some w1673, some w188,
  some w1727, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w134, none, none, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w1541, some w12987, some w1555, some w165, none, none, none, none,
  none, some w146, some w21, some w1872, some w160, some w897, none, none, none, none, none, none,
  some w159, some w23, none, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w2528, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w1442, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group10_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 0, 662249698900, 728120889940, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18626549793, 23211909921, 27181750833, 32373957921, 36946990113,
  41398265121, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 0,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373957924, 36343288404, 41398265124, 45507555620, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36343288389, 40926122565, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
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
  0, 2743559465
]⟩

private def group10_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108430999, group10_pathWords58, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords58.checked 17902108430999 = true from checked_of_cells (cells := group10_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, some w62, some w907, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w4345, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w134, some w319, none, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w584, some w165, none, none, none, none,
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
private def group10_pathWords59 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 662249698900, 726406821460, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32365631025, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588918179, 0,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41392043604, 45507555620, 0, 0, 0, 0,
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

private def group10_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108432919, group10_pathWords59, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group10_pathWords59.checked 17902108432919 = true from checked_of_cells (cells := group10_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w291, some w14, some w483, some w2334, some w2754,
  some w1727, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w176, none, none,
  none, none, some w73, some w22, some w352, some w407, some w1555, some w1951, none, none, none, none,
  none, some w146, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w159, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w200,
  some w170, some w1184, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w3964, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w14718, some w2662,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w6076
]
private def group10_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611505, 23211909921, 27181750833, 31763634225, 36344863281,
  41398265121, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946736724, 41398265124, 45503116884, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40853718375, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2743559457, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587390548, 2743559460, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2743559465
]⟩

private def group10_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108492439, group10_pathWords60, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 36
  validPaths := (show group10_pathWords60.checked 17902108492439 = true from checked_of_cells (cells := group10_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w100, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w67, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1443, some w14, some w1688, some w281, some w1575,
  some w1905, some w141, none, none, some w17, some w51, some w15, some w373, none, none, some w267, some w142,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2077, some w1585, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w284, some w282, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w1195, none, none, none, none, none, none, none, some w115,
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
private def group10_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690813985, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18583488289, 23211909921, 27173422881, 32373953569, 36946929441,
  41395058721, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793175874, 0,
  0, 41398265154, 45507564306, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 31763109924, 36946929444, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41390606181, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45507285846, 0, 0,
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

private def group10_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108492567, group10_pathWords61, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group10_pathWords61.checked 17902108492567 = true from checked_of_cells (cells := group10_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w182, some w143, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, some w97, some w62, some w814, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, some w483, some w2334, none,
  some w79, some w283, none, none, some w17, some w51, some w15, none, none, none, some w267, none,
  none, none, none, some w134, some w319, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w582, some w266, some w7959, some w2220, none, none, none, none,
  none, some w87, some w21, some w284, some w1577, some w2127, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w1183, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w295,
  none, none, none, none, some w193, some w1815, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6414, some w11226,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group10_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 434906896945, 508218087985, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 591146415700, 662249698900, 728048498260, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 27181750833, 31763634225, 0,
  40926265905, 43896951841, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 22588918179, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 41398249044, 45503030868, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 41398264389, 45503031141, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43896951849, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411681, 0, 0, 0,
  0, 2557891617, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391524, 2843944532, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group10_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108494359, group10_pathWords62, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group10_pathWords62.checked 17902108494359 = true from checked_of_cells (cells := group10_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group10_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, some w59, some w148, some w38, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, some w62, some w790, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1519, some w14, some w483, some w4345, some w188,
  some w79, some w1404, none, none, some w17, some w51, some w15, none, some w254, none, some w267, none,
  none, none, none, some w134, none, some w277, some w248, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w1643, some w10204, some w1403, some w165, none, none, none, none,
  none, some w87, some w21, some w1553, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w1423, some w192, none, none, none, none, none, none, none, some w1355,
  some w170, some w4182, none, none, none, none, none, none, none, none, some w1449, some w37,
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
private def group10_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 517983327265, 581519448625, 662372242465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 662249698900, 728116573780, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18626549793, 23211909921, 27181750833, 32365631025, 36946990113,
  40926265905, 45503370273, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373957954,
  0, 41398265154, 0, 0, 0, 0, 18630611475, 0, 27181681059,
  31763630499, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365426260, 36282447444, 40921806420, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946997829, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41398248534, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946990119, 40853718375, 45503370279, 0,
  0, 0, 0, 0, 0, 0, 0, 41396028024, 43774137976,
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

private def group10_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902108496407, group10_pathWords63, 3, [0, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group10_pathWords63.checked 17902108496407 = true from checked_of_cells (cells := group10_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch90 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group10_seed0, group10_seed1, group10_seed2, group10_seed3, group10_seed4, group10_seed5, group10_seed6, group10_seed7, group10_seed8, group10_seed9, group10_seed10, group10_seed11, group10_seed12, group10_seed13, group10_seed14, group10_seed15, group10_seed16, group10_seed17, group10_seed18, group10_seed19, group10_seed20, group10_seed21, group10_seed22, group10_seed23, group10_seed24, group10_seed25, group10_seed26, group10_seed27, group10_seed28, group10_seed29, group10_seed30, group10_seed31, group10_seed32, group10_seed33, group10_seed34, group10_seed35, group10_seed36, group10_seed37, group10_seed38, group10_seed39, group10_seed40, group10_seed41, group10_seed42, group10_seed43, group10_seed44, group10_seed45, group10_seed46, group10_seed47, group10_seed48, group10_seed49, group10_seed50, group10_seed51, group10_seed52, group10_seed53, group10_seed54, group10_seed55, group10_seed56, group10_seed57, group10_seed58, group10_seed59, group10_seed60, group10_seed61, group10_seed62, group10_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
